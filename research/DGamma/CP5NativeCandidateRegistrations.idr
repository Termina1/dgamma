module DGamma.CP5NativeCandidateRegistrations

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

private
0 childOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  RegistrationEvent name key world error value -> Nat
childOrdinal event = generationBirthOrdinal (eventChildGeneration event)

private
0 ordinalFromScan :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {ordinal : Nat} -> {index, finalIndex : RegistrationIndexState name} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne ordinal index tape finalIndex events ->
  (event : RegistrationEvent name key world error value) -> Elem event events -> LTE ordinal (childOrdinal event)
ordinalFromScan O20ActivationScanEnd _ none = void (uninhabited none)
ordinalFromScan (O20ActivationScanOrdinary _ _ _ _ _ rest) event member = lteSuccLeft (ordinalFromScan rest event member)
ordinalFromScan (O20ActivationScanDeleted _ _ _ _ rest) event member = lteSuccLeft (ordinalFromScan rest event member)
ordinalFromScan {index = MkRegistrationIndexState _ _ _ _} (O20ActivationScanRetained _ _ _ _ _) _ Here = reflexive
ordinalFromScan (O20ActivationScanRetained _ _ _ _ rest) event (There member) = lteSuccLeft (ordinalFromScan rest event member)

private
0 splitMember : {a : Type} -> {chosen : a} -> (xs : List a) -> Elem chosen xs ->
  (prior : List a ** later : List a ** xs = prior ++ (chosen :: later))
splitMember (chosen :: later) Here = ([] ** later ** Refl)
splitMember (x :: xs) (There found) = case splitMember xs found of
  (prior ** later ** exact) => ((x :: prior) ** later ** cong (x ::) exact)

private
0 removeUnchosen : {a : Type} -> {chosen, other : a} -> (prior, later : List a) ->
  Not (other = chosen) -> Elem other (prior ++ (chosen :: later)) -> Elem other (prior ++ later)
removeUnchosen [] _ distinct Here = void (distinct Refl)
removeUnchosen [] _ _ (There member) = member
removeUnchosen (_ :: _) _ _ Here = Here
removeUnchosen (_ :: prior) later distinct (There member) = There (removeUnchosen prior later distinct member)

private
0 injectSucc : {a, b : Nat} -> S a = S b -> a = b
injectSucc Refl = Refl

private
0 BeforeCover :
  {name, key, world, error : Type} -> {value : key -> Type} -> RegistrationGenerationBijection name ->
  List (RegistrationEvent name key world error value) -> List (RegistrationEvent name key world error value) -> Type
BeforeCover mapping available wanted = (event : RegistrationEvent name key world error value) ->
  Elem event wanted -> (peer : RegistrationEvent name key world error value **
    (Elem peer available, RegistrationEventMatch mapping peer event))

private
0 coverAfterMatch :
  {name, key, world, error : Type} -> {value : key -> Type} -> {mapping : RegistrationGenerationBijection name} ->
  (prior, later : List (RegistrationEvent name key world error value)) ->
  {chosen, head : RegistrationEvent name key world error value} ->
  {tail : List (RegistrationEvent name key world error value)} ->
  RegistrationEventMatch mapping chosen head ->
  ((event : RegistrationEvent name key world error value) -> Elem event tail -> Not (childOrdinal event = childOrdinal head)) ->
  BeforeCover mapping (prior ++ (chosen :: later)) (head :: tail) -> BeforeCover mapping (prior ++ later) tail
coverAfterMatch prior later headMatch distinct covered event member = case covered event (There member) of
  (peer ** (found, matched)) => (peer ** (removeUnchosen prior later (notConsumed peer matched) found, matched))
  where
    0 notConsumed : (peer : RegistrationEvent name key world error value) -> RegistrationEventMatch mapping peer event ->
      Not (peer = chosen)
    notConsumed _ matched Refl = distinct event member (cong generationBirthOrdinal
      (trans (sym (matchedChildGeneration matched)) (matchedChildGeneration headMatch)))

private
0 consumeRight :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {mapping : RegistrationGenerationBijection name} -> {lo, ro : Nat} ->
  {atL, atR, finalR : RegistrationIndexState name} ->
  {leftEnd, rightStart, rightEnd : SystemState name key value world error} -> {right : Transitions rightStart rightEnd} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne ro atR right finalR events ->
  (pending : List (RegistrationEvent name key world error value)) -> length pending = length events ->
  BeforeCover mapping pending events ->
  RegistrationTraceCorrespondence ne mapping lo atL (NoTransitions {state = leftEnd}) atL ro atR right finalR pending []
consumeRight O20ActivationScanEnd [] _ _ = RegistrationCorrespondenceEnd
consumeRight O20ActivationScanEnd (_ :: _) Refl _ impossible
consumeRight (O20ActivationScanOrdinary action edge rest shape ordinary later) pending len covered =
  SkipRightNonRegistration action edge rest shape ordinary (consumeRight later pending len covered)
consumeRight (O20ActivationScanDeleted edge rest shape deleted later) pending len covered =
  DiscardRightDeletedRegistration edge rest shape deleted (consumeRight later pending len covered)
consumeRight {name} {key} {world} {error} {value} {ne} {mapping} {lo} {ro} {atL} {atR = MkRegistrationIndexState live activations counts deleted}
    {finalR} {leftEnd} (O20ActivationScanRetained {child} {parent} {component} {events = restEvents}
      edge rest shape retained scanned) pending len covered =
  case covered (registrationEventAt @{ne} ro (MkRegistrationIndexState live activations counts deleted) child parent component) Here of
    (peer ** (found, matched)) => case splitMember pending found of
      (prior ** later ** exact) => pack peer matched prior later exact
  where
    0 headEvent : RegistrationEvent name key world error value
    headEvent = registrationEventAt @{ne} ro (MkRegistrationIndexState live activations counts deleted) child parent component

    0 distinct : (other : RegistrationEvent name key world error value) -> Elem other restEvents ->
      Not (childOrdinal other = childOrdinal headEvent)
    distinct other member same = succNotLTEpred (replace {p = LTE (S ro)} same (ordinalFromScan scanned other member))

    0 pack : (peer : RegistrationEvent name key world error value) -> RegistrationEventMatch mapping peer headEvent ->
      (prior, later : List (RegistrationEvent name key world error value)) -> (0 exact : pending = prior ++ (peer :: later)) ->
      RegistrationTraceCorrespondence ne mapping lo atL (NoTransitions {state = leftEnd}) atL ro (MkRegistrationIndexState live activations counts deleted)
        (MoreTransitions edge rest) finalR pending []
    pack peer matched prior later exact = replace
      {p = \available => RegistrationTraceCorrespondence ne mapping lo atL (NoTransitions {state = leftEnd}) atL ro (MkRegistrationIndexState live activations counts deleted)
        (MoreTransitions edge rest) finalR available []} (sym exact)
      (MatchRightWithPendingLeft edge rest shape retained prior peer later matched
        (consumeRight scanned (prior ++ later)
          (injectSucc (trans (sym (o20ChronologyRotationLength prior peer later)) (trans (sym (cong length exact)) len)))
          (coverAfterMatch prior later matched distinct
            (replace {p = \available => BeforeCover mapping available (headEvent :: restEvents)} exact covered))))

private
0 queue : {a : Type} -> List a -> List a -> List a
queue pending [] = pending
queue pending (event :: rest) = queue (event :: pending) rest

private
0 queueLength : {a : Type} -> (pending, events : List a) -> length (queue pending events) = length pending + length events
queueLength pending [] = sym (plusZeroRightNeutral (length pending))
queueLength pending (event :: rest) = trans (queueLength (event :: pending) rest) (plusSuccRightSucc (length pending) (length rest))

private
0 queueMember : {a : Type} -> {event : a} -> (pending, events : List a) ->
  Either (Elem event pending) (Elem event events) -> Elem event (queue pending events)
queueMember _ [] (Left found) = found
queueMember _ [] (Right none) = void (uninhabited none)
queueMember pending (x :: xs) (Left found) = queueMember (x :: pending) xs (Left (There found))
queueMember pending (x :: xs) (Right Here) = queueMember (x :: pending) xs (Left Here)
queueMember pending (x :: xs) (Right (There found)) = queueMember (x :: pending) xs (Right found)

private
0 queueLeft :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {mapping : RegistrationGenerationBijection name} -> {lo, ro : Nat} ->
  {atL, atR, finalL, finalR : RegistrationIndexState name} ->
  {leftStart, leftEnd, rightStart, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftStart leftEnd} -> {right : Transitions rightStart rightEnd} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne lo atL left finalL events -> (pending : List (RegistrationEvent name key world error value)) ->
  (0 finish : (endAt : Nat) -> RegistrationTraceCorrespondence ne mapping endAt finalL
    (NoTransitions {state = leftEnd}) finalL ro atR right finalR (queue pending events) []) ->
  RegistrationTraceCorrespondence ne mapping lo atL left finalL ro atR right finalR pending []
queueLeft {lo} O20ActivationScanEnd pending finish = finish lo
queueLeft (O20ActivationScanOrdinary action edge rest shape ordinary later) pending finish =
  SkipLeftNonRegistration action edge rest shape ordinary (queueLeft later pending finish)
queueLeft (O20ActivationScanDeleted edge rest shape deleted later) pending finish =
  DiscardLeftDeletedRegistration edge rest shape deleted (queueLeft later pending finish)
queueLeft {ne} {lo} {atL} (O20ActivationScanRetained {child} {parent} {component} edge rest shape retained scanned) pending finish =
  QueueLeftGeneratedRegistration edge rest shape retained
    (queueLeft scanned (registrationEventAt @{ne} lo atL child parent component :: pending) finish)

||| Rebuild CP3's asynchronous registration correspondence from two exact
||| native scans. It suffices that the retained lists have equal length and
||| every right event has a matched left row. Distinct physical birth ordinals
||| prevent two right events consuming the same left row. Deleted births do
||| not consume rows. No agreement of the physical birth orders is necessary.
export
0 candidateRegistrationTree :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {mapping : RegistrationGenerationBijection name} ->
  {startL, endL, startR, endR : SystemState name key value world error} ->
  {left : Transitions startL endL} -> {right : Transitions startR endR} ->
  {finalL, finalR : RegistrationIndexState name} ->
  {ls, rs : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex left finalL ls ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex right finalR rs ->
  length ls = length rs ->
  ((event : RegistrationEvent name key world error value) -> Elem event rs ->
    (peer : RegistrationEvent name key world error value ** (Elem peer ls, RegistrationEventMatch mapping peer event))) ->
  (tree : RegistrationCorrespondenceByGeneration ne mapping left right **
    (leftFinalIndex tree = finalL, rightFinalIndex tree = finalR))
candidateRegistrationTree {finalL} {finalR} {ls} left right len covered =
  (MkRegistrationCorrespondenceByGeneration finalL finalR (queueLeft left []
    (\_ => consumeRight right (queue [] ls) (trans (queueLength [] ls) len)
      (\event, member => case covered event member of
        (peer ** (found, matched)) => (peer ** (queueMember [] ls (Right found), matched))))) ** (Refl, Refl))

private
0 mappedMember : {a, b : Type} -> (f : a -> b) -> (xs : List a) -> {y : b} -> Elem y (map f xs) ->
  (x : a ** (Elem x xs, f x = y))
mappedMember f (_ :: _) Here = (_ ** (Here, Refl))
mappedMember f (_ :: rest) (There later) = case mappedMember f rest later of
  (x ** (member, exact)) => (x ** (There member, exact))

||| Each scanner-retained birth has its own physical transition ordinal.
export
0 nativeBirthOrdinalsDistinct :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {ordinal : Nat} -> {index, finalIndex : RegistrationIndexState name} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne ordinal index tape finalIndex events -> UniqueKeys (map (generationBirthOrdinal . eventChildGeneration) events)
nativeBirthOrdinalsDistinct O20ActivationScanEnd = UniqueNil
nativeBirthOrdinalsDistinct (O20ActivationScanOrdinary _ _ _ _ _ rest) = nativeBirthOrdinalsDistinct rest
nativeBirthOrdinalsDistinct (O20ActivationScanDeleted _ _ _ _ rest) = nativeBirthOrdinalsDistinct rest
nativeBirthOrdinalsDistinct {ordinal} {index = MkRegistrationIndexState _ _ _ _}
    (O20ActivationScanRetained {events = restEvents} _ _ _ _ rest) =
  UniqueCons reject (nativeBirthOrdinalsDistinct rest)
  where
    0 reject : Elem ordinal (map (generationBirthOrdinal . eventChildGeneration) restEvents) -> Void
    reject found = case mappedMember (generationBirthOrdinal . eventChildGeneration) restEvents found of
      (event ** (member, equal)) => succNotLTEpred (replace {p = LTE (S ordinal)} equal (ordinalFromScan rest event member))

private
0 deleteFromUnique : {a : Type} -> {x : a} -> (prior, later : List a) ->
  UniqueKeys (prior ++ (x :: later)) -> UniqueKeys (prior ++ later)
deleteFromUnique [] _ (UniqueCons _ tail) = tail
deleteFromUnique {x} (head :: prior) later (UniqueCons outside tail) =
  UniqueCons (outside . include prior later) (deleteFromUnique prior later tail)
  where
    0 include : (pre, post : List a) -> Elem head (pre ++ post) -> Elem head (pre ++ (x :: post))
    include [] post found = There found
    include (_ :: _) post Here = Here
    include (_ :: pre) post (There member) = There (include pre post member)

||| Inclusion of a duplicate-free finite word into another duplicate-free
||| word bounds its length. This proves cardinality without assuming an
||| executable comparison for the (possibly dependent) row payloads.
export
0 nativeFiniteLengthBound : {a : Type} -> (xs, ys : List a) -> UniqueKeys xs -> UniqueKeys ys ->
  ((item : a) -> Elem item xs -> Elem item ys) -> LTE (length xs) (length ys)
nativeFiniteLengthBound [] _ UniqueNil _ _ = LTEZero
nativeFiniteLengthBound (head :: rest) ys (UniqueCons fresh uniqueL) uniqueR covers =
  case splitMember ys (covers head Here) of
    (prior ** later ** split) => replace {p = LTE (S (length rest))}
      (trans (sym (o20ChronologyRotationLength prior head later)) (sym (cong length split)))
      (LTESucc (nativeFiniteLengthBound rest (prior ++ later) uniqueL
        (deleteFromUnique prior later (replace {p = UniqueKeys} split uniqueR))
        (\item, inside => removeUnchosen prior later (\same => fresh (replace {p = \key => Elem key rest} same inside))
          (replace {p = Elem item} split (covers item (There inside))))))

export
0 nativeFiniteMapDistinct : {a, b : Type} -> (f : a -> b) ->
  ({0 l, r : a} -> f l = f r -> l = r) -> (xs : List a) -> UniqueKeys xs -> UniqueKeys (map f xs)
nativeFiniteMapDistinct f injective [] UniqueNil = UniqueNil
nativeFiniteMapDistinct f injective (head :: tail) (UniqueCons fresh rest) = UniqueCons reject (nativeFiniteMapDistinct f injective tail rest)
  where
    0 reject : Elem (f head) (map f tail) -> Void
    reject seen = case mappedMember f tail seen of
      (x ** (member, exact)) => fresh (replace {p = \key => Elem key tail} (injective exact) member)

public export
data AscendingBirthRows : {row : Type} -> (site : row -> Nat) -> List row -> Type where
  EndBirthRows : {row : Type} -> {site : row -> Nat} -> AscendingBirthRows site []
  MoreBirthRows : {row : Type} -> {site : row -> Nat} -> {head : row} -> {tail : List row} ->
    (0 later : (item : row) -> Elem item tail -> LT (site head) (site item)) ->
    AscendingBirthRows site tail -> AscendingBirthRows site (head :: tail)

||| Retained scanner rows are in strict physical birth order. Skipped and
||| classified discarded steps advance the same clock, not the row list.
export
0 nativeBirthRowsAscending :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {ordinal : Nat} -> {index, finalIndex : RegistrationIndexState name} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne ordinal index tape finalIndex events -> AscendingBirthRows (generationBirthOrdinal . eventChildGeneration) events
nativeBirthRowsAscending O20ActivationScanEnd = EndBirthRows
nativeBirthRowsAscending (O20ActivationScanOrdinary _ _ _ _ _ rest) = nativeBirthRowsAscending rest
nativeBirthRowsAscending (O20ActivationScanDeleted _ _ _ _ rest) = nativeBirthRowsAscending rest
nativeBirthRowsAscending {index = MkRegistrationIndexState _ _ _ _} (O20ActivationScanRetained _ _ _ _ rest) =
  MoreBirthRows (ordinalFromScan rest) (nativeBirthRowsAscending rest)

export
0 nativeFiniteResolveRow : {a, b : Type} -> (keyOf : a -> b) -> {rows : List a} -> {x, y : a} ->
  UniqueKeys (map keyOf rows) -> Elem x rows -> Elem y rows -> keyOf x = keyOf y -> x = y
nativeFiniteResolveRow keyOf (UniqueCons fresh _) Here Here same = Refl
nativeFiniteResolveRow {rows = _ :: tail} keyOf (UniqueCons fresh _) Here (There later) same =
  void (fresh (replace {p = \key => Elem key (map keyOf tail)} (sym same) (elemMap keyOf later)))
nativeFiniteResolveRow {rows = _ :: tail} keyOf (UniqueCons fresh _) (There later) Here same =
  void (fresh (replace {p = \key => Elem key (map keyOf tail)} same (elemMap keyOf later)))
nativeFiniteResolveRow keyOf (UniqueCons _ rest) (There a) (There b) same = nativeFiniteResolveRow keyOf rest a b same
