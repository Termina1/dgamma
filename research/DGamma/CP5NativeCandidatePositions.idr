module DGamma.CP5NativeCandidatePositions

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5NativeCandidateRegistrations
import DGamma.CP5NativeCandidateSiteMap
import DGamma.CP5NativeCandidateSiteRegistrations
import DGamma.CP5O20ActivationPositionStepSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

private
activationOwner : {name : Type} -> RegistrationActivation name -> name
activationOwner = generationName . activationParentGeneration

private
0 sameKeyOwner : {name : Type} -> (ne : DecEq name) -> (a, b : RegistrationActivation name) ->
  sameRegistrationActivation @{ne} a b = True -> activationOwner a = activationOwner b
sameKeyOwner ne (MkRegistrationActivation (MkRegistrationGeneration x i) beginL) (MkRegistrationActivation (MkRegistrationGeneration y j) beginR) same
  with (decEq @{ne} x y)
  sameKeyOwner ne (MkRegistrationActivation (MkRegistrationGeneration x i) beginL) (MkRegistrationActivation (MkRegistrationGeneration x j) beginR) same | Yes Refl = Refl
  sameKeyOwner ne (MkRegistrationActivation (MkRegistrationGeneration x i) beginL) (MkRegistrationActivation (MkRegistrationGeneration y j) beginR) Refl | No apart impossible

private
0 foreignCount : {name : Type} -> (ne : DecEq name) -> (watch, update : RegistrationActivation name) ->
  Not (activationOwner watch = activationOwner update) -> (counts : List (RegistrationActivation name, Nat)) ->
  childrenBornInActivation @{ne} watch (incrementChildrenBornInActivation @{ne} update counts) = childrenBornInActivation @{ne} watch counts
foreignCount ne watch update apart [] with (sameRegistrationActivation @{ne} watch update) proof eq
  foreignCount ne watch update apart [] | True = void (apart (sameKeyOwner ne watch update eq))
  foreignCount ne watch update apart [] | False = Refl
foreignCount ne watch update apart ((head, count) :: rest) with (sameRegistrationActivation @{ne} update head) proof changed
  foreignCount ne watch update apart ((head, count) :: rest) | True with (sameRegistrationActivation @{ne} watch head) proof watches
    foreignCount ne watch update apart ((head, count) :: rest) | True | True = void (apart
      (trans (sameKeyOwner ne watch head watches) (sym (sameKeyOwner ne update head changed))))
    foreignCount ne watch update apart ((head, count) :: rest) | True | False = Refl
  foreignCount ne watch update apart ((head, count) :: rest) | False with (sameRegistrationActivation @{ne} watch head)
    foreignCount ne watch update apart ((head, count) :: rest) | False | True = Refl
    foreignCount ne watch update apart ((head, count) :: rest) | False | False = foreignCount ne watch update apart rest

private
0 countForParent : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> name -> List (RegistrationEvent name key world error value) -> Nat
countForParent ne parent [] = Z
countForParent ne parent (row :: rest) = case decEq @{ne} (eventParent row) parent of
  Yes _ => S (countForParent ne parent rest)
  No _ => countForParent ne parent rest

private
0 counterAfterEarlier :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (parent : name) -> (watch : RegistrationActivation name) -> activationOwner watch = parent ->
  (rows : List (RegistrationEvent name key world error value)) ->
  ((row : RegistrationEvent name key world error value) -> Elem row rows ->
    (marker : RegistrationActivation name ** (eventParentActivation row = Just marker, activationOwner marker = eventParent row))) ->
  ((row : RegistrationEvent name key world error value) -> Elem row rows -> eventParent row = parent -> eventParentActivation row = Just watch) ->
  (base : List (RegistrationActivation name, Nat)) ->
  childrenBornInActivation @{ne} watch (o20ReplayRetainedEventCounts ne rows base) =
  childrenBornInActivation @{ne} watch base + countForParent ne parent rows
counterAfterEarlier ne parent watch owner [] _ _ base = sym (plusZeroRightNeutral (childrenBornInActivation @{ne} watch base))
counterAfterEarlier {name} {key} {world} {error} {value} ne parent watch owner (row :: rest) readMarker sameMarker base =
  decide (decEq @{ne} (eventParent row) parent) Refl
  where
    0 go : (next : List (RegistrationActivation name, Nat)) ->
      childrenBornInActivation @{ne} watch (o20ReplayRetainedEventCounts ne rest next) =
      childrenBornInActivation @{ne} watch next + countForParent ne parent rest
    go next = counterAfterEarlier ne parent watch owner rest (\later, member => readMarker later (There member))
      (\later, member, same => sameMarker later (There member) same) next

    0 advance : (marker : RegistrationActivation name) -> eventParentActivation row = Just marker ->
      childrenBornInActivation @{ne} watch (o20ReplayRetainedEventCounts ne (row :: rest) base) =
      childrenBornInActivation @{ne} watch (incrementChildrenBornInActivation @{ne} marker base) + countForParent ne parent rest
    advance marker found = rewrite found in go (incrementChildrenBornInActivation @{ne} marker base)

    0 decide : (seen : Dec (eventParent row = parent)) -> decEq @{ne} (eventParent row) parent = seen ->
      childrenBornInActivation @{ne} watch (o20ReplayRetainedEventCounts ne (row :: rest) base) =
      childrenBornInActivation @{ne} watch base + countForParent ne parent (row :: rest)
    decide (Yes same) found = replace {p = \n => childrenBornInActivation @{ne} watch (o20ReplayRetainedEventCounts ne (row :: rest) base) = n}
      ((rewrite found in plusSuccRightSucc (childrenBornInActivation @{ne} watch base) (countForParent ne parent rest)))
      (trans (advance watch (sameMarker row Here same))
        (cong (+ countForParent ne parent rest) (o20IncrementActivationCount ne watch base)))
    decide (No apart) found = case readMarker row Here of
      (marker ** (present, other)) => trans (advance marker present) (rewrite found in
        cong (+ countForParent ne parent rest) (foreignCount ne watch marker (\same => apart (trans (sym other) (trans (sym same) owner))) base))

private
0 prefixMember : {a : Type} -> {x : a} -> (prior : List a) -> (later : List a) -> Elem x prior -> Elem x (prior ++ later)
prefixMember (_ :: _) _ Here = Here
prefixMember (_ :: rest) later (There member) = There (prefixMember rest later member)

private
0 atPrefixEnd : {a : Type} -> (prior : List a) -> {x : a} -> {later : List a} -> Elem x (prior ++ (x :: later))
atPrefixEnd [] = Here
atPrefixEnd (_ :: rest) = There (atPrefixEnd rest)

||| In an original native trace, the retained scanner's actual parent-local position
||| is exactly the number of earlier retained births by that same actor.
||| The equality uses the checked unique Begin, not slots preassigned to
||| the child by the normalizer.
export
0 positionAtRetainedPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} -> {index : RegistrationIndexState name} ->
  AlignedTransitions name key world error value ne ke tape -> UniqueRawNameInsertions name key world error value ne ke tape ->
  (prior : List (RegistrationEvent name key world error value)) -> (event : RegistrationEvent name key world error value) ->
  (later : List (RegistrationEvent name key world error value)) ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex tape index (prior ++ (event :: later)) ->
  eventChildPosition event = countForParent ne (eventParent event) prior
positionAtRetainedPrefix {name} {key} {world} {error} {value} {ne} aligned unique prior event later scanned =
  case candidateEventActivation aligned scanned event (atPrefixEnd prior) of
    (marker ** (present, owner)) => trans (readPosition marker present)
      (counterAfterEarlier ne (eventParent event) marker owner prior readMarker (sameMarker marker present) [])
  where
    0 readMarker : (row : RegistrationEvent name key world error value) -> Elem row prior ->
      (marker : RegistrationActivation name ** (eventParentActivation row = Just marker, activationOwner marker = eventParent row))
    readMarker row member = candidateEventActivation aligned scanned row (prefixMember prior (event :: later) member)

    0 sameMarker : (marker : RegistrationActivation name) -> eventParentActivation event = Just marker ->
      (row : RegistrationEvent name key world error value) -> Elem row prior -> eventParent row = eventParent event -> eventParentActivation row = Just marker
    sameMarker marker present row member parent = trans (retainedRowsSameActivation aligned unique scanned row event
      (prefixMember prior (event :: later) member) (atPrefixEnd prior) parent) present

    0 readPosition : (marker : RegistrationActivation name) -> eventParentActivation event = Just marker ->
      eventChildPosition event = childrenBornInActivation @{ne} marker (o20ReplayRetainedEventCounts ne prior [])
    readPosition marker present = trans (o20ChronologicalPositionAtPrefix ne prior event later []
      (o20NativeChronologicalPositions ne 0 emptyRegistrationIndex _ _ (prior ++ (event :: later)) scanned))
      (rewrite present in Refl)

public export
birthSite : {name, key, world, error : Type} -> {value : key -> Type} -> RegistrationEvent name key world error value -> Nat
birthSite = generationBirthOrdinal . eventChildGeneration

private
isEarlierOfParent : {name, key, world, error : Type} -> {value : key -> Type} -> DecEq name ->
  RegistrationEvent name key world error value -> RegistrationEvent name key world error value -> Bool
isEarlierOfParent ne event row = case decEq @{ne} (eventParent row) (eventParent event) of
  No _ => False
  Yes _ => case isLT (birthSite row) (birthSite event) of
    Yes _ => True
    No _ => False

public export
0 earlierNativeBirths : {name, key, world, error : Type} -> {value : key -> Type} -> DecEq name ->
  RegistrationEvent name key world error value -> List (RegistrationEvent name key world error value) ->
    List (RegistrationEvent name key world error value)
earlierNativeBirths ne event = filter (isEarlierOfParent ne event)

private
0 reflectEarlier : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (event, row : RegistrationEvent name key world error value) -> isEarlierOfParent ne event row = True ->
  (eventParent row = eventParent event, LT (birthSite row) (birthSite event))
reflectEarlier ne event row yes with (decEq @{ne} (eventParent row) (eventParent event))
  reflectEarlier ne event row Refl | No apart impossible
  reflectEarlier ne event row yes | Yes parent with (isLT (birthSite row) (birthSite event))
    reflectEarlier ne event row Refl | Yes parent | No notBefore impossible
    reflectEarlier ne event row yes | Yes parent | Yes earlier = (parent, earlier)

private
0 proveEarlier : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (event, row : RegistrationEvent name key world error value) -> eventParent row = eventParent event -> LT (birthSite row) (birthSite event) ->
  isEarlierOfParent ne event row = True
proveEarlier ne event row parent earlier with (decEq @{ne} (eventParent row) (eventParent event))
  proveEarlier ne event row parent earlier | No apart = void (apart parent)
  proveEarlier ne event row parent earlier | Yes same with (isLT (birthSite row) (birthSite event))
    proveEarlier ne event row parent earlier | Yes same | No notBefore = void (notBefore earlier)
    proveEarlier ne event row parent earlier | Yes same | Yes witnessed = Refl

private
0 rejectEarlier : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (event, row : RegistrationEvent name key world error value) -> Not (LT (birthSite row) (birthSite event)) ->
    isEarlierOfParent ne event row = False
rejectEarlier ne event row notBefore with (isEarlierOfParent ne event row) proof check
  rejectEarlier ne event row notBefore | False = Refl
  rejectEarlier ne event row notBefore | True = void (notBefore (snd (reflectEarlier ne event row check)))

private
0 emptyFilterBy : {a : Type} -> (test : a -> Bool) -> (xs : List a) ->
  ((item : a) -> Elem item xs -> test item = False) -> filter test xs = []
emptyFilterBy test [] reject = Refl
emptyFilterBy test (head :: tail) reject = rewrite reject head Here in
  emptyFilterBy test tail (\item, later => reject item (There later))

private
0 earlierFilterLength :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (event : RegistrationEvent name key world error value) -> (prior, later : List (RegistrationEvent name key world error value)) ->
  AscendingBirthRows birthSite (prior ++ (event :: later)) ->
  length (earlierNativeBirths ne event (prior ++ (event :: later))) = countForParent ne (eventParent event) prior
earlierFilterLength ne event [] later (MoreBirthRows below ordered) = cong length (emptyFilterBy (isEarlierOfParent ne event) (event :: later) exclude)
  where
    0 exclude : (row : RegistrationEvent name key world error value) -> Elem row (event :: later) -> isEarlierOfParent ne event row = False
    exclude _ Here = rejectEarlier ne event event succNotLTEpred
    exclude row (There found) = rejectEarlier ne event row (\tooEarly => LTImpliesNotGTE (below row found) (lteSuccLeft tooEarly))
earlierFilterLength {name} {key} {world} {error} {value} ne event (head :: rest) later (MoreBirthRows below ordered) =
  testParent (decEq @{ne} (eventParent head) (eventParent event)) Refl
  where
    0 testParent : (seen : Dec (eventParent head = eventParent event)) -> decEq @{ne} (eventParent head) (eventParent event) = seen ->
      length (earlierNativeBirths ne event ((head :: rest) ++ (event :: later))) = countForParent ne (eventParent event) (head :: rest)
    testParent (Yes parent) observed = rewrite proveEarlier ne event head parent (below event (atPrefixEnd rest)) in rewrite observed in
      cong S (earlierFilterLength ne event rest later ordered)
    testParent (No apart) observed = rewrite exclude in rewrite observed in earlierFilterLength ne event rest later ordered
      where
        0 exclude : isEarlierOfParent ne event head = False
        exclude = rewrite observed in Refl

private
0 splitAtEvent : {a : Type} -> {event : a} -> (rows : List a) -> Elem event rows ->
  (prior : List a ** later : List a ** rows = prior ++ (event :: later))
splitAtEvent (_ :: later) Here = ([] ** later ** Refl)
splitAtEvent (head :: rest) (There member) = case splitAtEvent rest member of
  (prior ** later ** exact) => ((head :: prior) ** later ** cong (head ::) exact)

||| Parent-local position is the size of the actual same-parent set at
||| strictly earlier physical birth ordinals.
export
0 retainedPositionCountsEarlier :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  AlignedTransitions name key world error value ne ke tape -> UniqueRawNameInsertions name key world error value ne ke tape ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex tape index events ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  eventChildPosition event = length (earlierNativeBirths ne event events)
retainedPositionCountsEarlier {ne} {tape} {index} {events} aligned unique scanned event member =
  case splitAtEvent events member of
    (prior ** later ** exact) => trans (positionAtRetainedPrefix aligned unique prior event later
      (replace {p = O20NativeActivationScan ne 0 emptyRegistrationIndex tape index} exact scanned))
      (trans (sym (earlierFilterLength ne event prior later (replace {p = AscendingBirthRows birthSite} exact (nativeBirthRowsAscending scanned))))
        (sym (cong (length . earlierNativeBirths ne event) exact)))

||| Closing-free specialization of the retained native position readback.
export
0 nativePositionCountsEarlier :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  (cap : ReplayInvariantBundle name key world error value protocol ne ke tape) ->
  NoClosingEpisodes name key world error value ne ke tape -> UniqueRawNameInsertions name key world error value ne ke tape ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex tape index events ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  eventChildPosition event = length (earlierNativeBirths ne event events)
nativePositionCountsEarlier cap _ unique scanned = retainedPositionCountsEarlier (replayAligned cap) unique scanned

private
0 readFilter : {a : Type} -> (test : a -> Bool) -> (xs : List a) -> {x : a} -> Elem x (filter test xs) -> (Elem x xs, test x = True)
readFilter test [] none = void (uninhabited none)
readFilter test (head :: tail) member with (test head) proof chosen
  readFilter test (head :: tail) Here | True = (Here, chosen)
  readFilter test (head :: tail) (There later) | True = case readFilter test tail later of
    (member, yes) => (There member, yes)
  readFilter test (head :: tail) member | False = case readFilter test tail member of
    (later, yes) => (There later, yes)

private
0 putFilter : {a : Type} -> (test : a -> Bool) -> (xs : List a) -> {x : a} -> Elem x xs -> test x = True -> Elem x (filter test xs)
putFilter test (_ :: _) Here yes = rewrite yes in Here
putFilter test (head :: tail) (There later) yes with (test head)
  putFilter test (head :: tail) (There later) yes | True = There (putFilter test tail later yes)
  putFilter test (head :: tail) (There later) yes | False = putFilter test tail later yes

private
0 readMapped : {a, b : Type} -> (keyOf : a -> b) -> (xs : List a) -> {k : b} -> Elem k (map keyOf xs) ->
  (found : a ** (Elem found xs, keyOf found = k))
readMapped keyOf (_ :: _) Here = (_ ** (Here, Refl))
readMapped keyOf (_ :: tail) (There later) = case readMapped keyOf tail later of
  (found ** (member, exact)) => (found ** (There member, exact))

private
0 distinctAfterFilter : {a, b : Type} -> (test : a -> Bool) -> (keyOf : a -> b) -> (xs : List a) ->
  UniqueKeys (map keyOf xs) -> UniqueKeys (map keyOf (filter test xs))
distinctAfterFilter test keyOf [] UniqueNil = UniqueNil
distinctAfterFilter test keyOf (head :: tail) (UniqueCons fresh unique) with (test head)
  distinctAfterFilter test keyOf (head :: tail) (UniqueCons fresh unique) | False = distinctAfterFilter test keyOf tail unique
  distinctAfterFilter test keyOf (head :: tail) (UniqueCons fresh unique) | True = UniqueCons forbid (distinctAfterFilter test keyOf tail unique)
    where
      0 forbid : Elem (keyOf head) (map keyOf (filter test tail)) -> Void
      forbid duplicate = case readMapped keyOf (filter test tail) duplicate of
        (found ** (inside, exact)) => fresh (replace {p = \key => Elem key (map keyOf tail)} exact
          (elemMap keyOf (fst (readFilter test tail inside))))

||| Parent-local relative order of authenticated retained birth rows. Both
||| maps concern actual physical ordinals, not original candidate rank guesses.
public export
0 CandidateParentOrder : {name, key, world, error : Type} -> {value : key -> Type} ->
  (Nat -> Nat) -> List (RegistrationEvent name key world error value) -> Type
CandidateParentOrder move rows =
  (before, afterState : RegistrationEvent name key world error value) -> Elem before rows -> Elem afterState rows ->
  eventParent before = eventParent afterState -> LT (birthSite before) (birthSite afterState) ->
  LT (move (birthSite before)) (move (birthSite afterState))

private
0 birthSiteMoved : {name : Type} -> (f : Nat -> Nat) -> (stamp : RegistrationGeneration name) ->
  generationBirthOrdinal (moveBirthOrdinal f stamp) = f (generationBirthOrdinal stamp)
birthSiteMoved f (MkRegistrationGeneration actor site) = Refl

private
0 earlierRowImage :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {indexL, indexR : RegistrationIndexState name} -> {eventsL, eventsR : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex left indexL eventsL -> O20NativeActivationScan ne 0 emptyRegistrationIndex right indexR eventsR ->
  ReplayInvariantBundle name key world error value protocol ne ke right -> NoClosingEpisodes name key world error value ne ke right ->
  (mapSite : Nat -> Nat) -> ({act : Action name key value world error} -> (before : LocatedActionOccurrence act left) ->
    (afterState : LocatedActionOccurrence act right ** mapSite (locatedActionOrdinal before) = locatedActionOrdinal afterState)) ->
  CandidateParentOrder mapSite eventsL ->
  (eventL, eventR : RegistrationEvent name key world error value) -> Elem eventL eventsL -> eventParent eventL = eventParent eventR ->
  mapSite (birthSite eventL) = birthSite eventR ->
  (row : RegistrationEvent name key world error value) -> Elem row (earlierNativeBirths ne eventL eventsL) ->
  (peer : RegistrationEvent name key world error value ** (Elem peer (earlierNativeBirths ne eventR eventsR), mapSite (birthSite row) = birthSite peer))
earlierRowImage {ne} {eventsL} {eventsR} scanL scanR capR noCloseR mapSite image local eventL eventR member sameParent sameSite row prior =
  case readFilter (isEarlierOfParent ne eventL) eventsL prior of
    (inLeft, earlier) => case reflectEarlier ne eventL row earlier of
      (owner, before) => case siteBirthRow scanL scanR capR noCloseR mapSite image row inLeft of
        (peer ** (inRight, _, peerParent, _, mapped)) => comeThrough peer inRight (trans peerParent (trans owner sameParent))
          (trans (sym (birthSiteMoved mapSite (eventChildGeneration row))) (cong generationBirthOrdinal mapped))
          (local row eventL inLeft member owner before)
  where
    0 comeThrough : (peer : RegistrationEvent name key world error value) -> Elem peer eventsR ->
      eventParent peer = eventParent eventR -> mapSite (birthSite row) = birthSite peer ->
      LT (mapSite (birthSite row)) (mapSite (birthSite eventL)) ->
      (target : RegistrationEvent name key world error value ** (Elem target (earlierNativeBirths ne eventR eventsR), mapSite (birthSite row) = birthSite target))
    comeThrough peer inRight owner mapped earlier = (peer **
      (putFilter (isEarlierOfParent ne eventR) eventsR inRight
        (proveEarlier ne eventR peer owner (replace {p = \sites => LT (fst sites) (snd sites)} (cong2 (,) mapped sameSite) earlier)), mapped))

private
0 equallyManyAtSites :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (mapSite : NameBijection Nat) -> (ls, rs : List (RegistrationEvent name key world error value)) ->
  UniqueKeys (map birthSite ls) -> UniqueKeys (map birthSite rs) ->
  ((row : RegistrationEvent name key world error value) -> Elem row ls ->
    (peer : RegistrationEvent name key world error value ** (Elem peer rs, renameForward mapSite (birthSite row) = birthSite peer))) ->
  ((row : RegistrationEvent name key world error value) -> Elem row rs ->
    (peer : RegistrationEvent name key world error value ** (Elem peer ls, renameBackward mapSite (birthSite row) = birthSite peer))) ->
  length ls = length rs
equallyManyAtSites {name} {key} {world} {error} {value} mapSite ls rs uniqueL uniqueR f g =
  trans (sym (lengthMap {f = renameForward mapSite . birthSite} ls))
    (trans (antisymmetric
      (nativeFiniteLengthBound (map (renameForward mapSite . birthSite) ls) (map birthSite rs) lifted uniqueR forward)
      (nativeFiniteLengthBound (map birthSite rs) (map (renameForward mapSite . birthSite) ls) uniqueR lifted backward))
      (lengthMap {f = birthSite} rs))
  where
    0 inj : {0 a, b : Nat} -> renameForward mapSite a = renameForward mapSite b -> a = b
    inj {a} {b} same = trans (sym (renameLeftInverse mapSite a))
      (trans (cong (renameBackward mapSite) same) (renameLeftInverse mapSite b))

    0 lifted : UniqueKeys (map (renameForward mapSite . birthSite) ls)
    lifted = replace {p = UniqueKeys} (mapFusion (renameForward mapSite) birthSite ls)
      (nativeFiniteMapDistinct (renameForward mapSite) inj (map birthSite ls) uniqueL)

    0 forward : (ordinal : Nat) -> Elem ordinal (map (renameForward mapSite . birthSite) ls) -> Elem ordinal (map birthSite rs)
    forward ordinal member = case readMapped (renameForward mapSite . birthSite) ls member of
      (row ** (found, same)) => case f row found of
        (peer ** (there, mapped)) => replace {p = \n => Elem n (map birthSite rs)}
          (trans (sym mapped) same) (elemMap birthSite there)

    0 backward : (ordinal : Nat) -> Elem ordinal (map birthSite rs) -> Elem ordinal (map (renameForward mapSite . birthSite) ls)
    backward ordinal member = case readMapped birthSite rs member of
      (row ** (found, same)) => case g row found of
        (peer ** (there, mapped)) => replace {p = \n => Elem n (map (renameForward mapSite . birthSite) ls)}
          (trans (cong (renameForward mapSite) (sym mapped)) (trans (renameRightInverse mapSite (birthSite row)) same))
          (elemMap (renameForward mapSite . birthSite) there)

||| Preserving only the order of registrations by the same parent suffices
||| for native equality of parent-local positions. A literal slot replay can
||| freely reorder registrations in different parent activations.
export
0 candidatePositionsFromParentOrder :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (sites : LiteralSiteReplay left right) ->
  (capL : ReplayInvariantBundle name key world error value protocol ne ke left) ->
  (capR : ReplayInvariantBundle name key world error value protocol ne ke right) ->
  NoClosingEpisodes name key world error value ne ke left -> NoClosingEpisodes name key world error value ne ke right ->
  UniqueRawNameInsertions name key world error value ne ke left -> UniqueRawNameInsertions name key world error value ne ke right ->
  {indexL, indexR : RegistrationIndexState name} -> {eventsL, eventsR : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex left indexL eventsL -> O20NativeActivationScan ne 0 emptyRegistrationIndex right indexR eventsR ->
  CandidateParentOrder (renameForward (literalSiteMap sites)) eventsL -> CandidateParentOrder (renameBackward (literalSiteMap sites)) eventsR ->
  CandidateRegistrationPositions (generationThroughSites (literalSiteMap sites)) eventsL eventsR
candidatePositionsFromParentOrder {name} {key} {world} {error} {value} {ne} sites capL capR noCloseL noCloseR uniqueL uniqueR
    {eventsL} {eventsR} scanL scanR localL localR eventL eventR inL inR moved =
  trans (nativePositionCountsEarlier capL noCloseL uniqueL scanL eventL inL)
    (trans (sameCount (mappedParent matchedSite)) (sym (nativePositionCountsEarlier capR noCloseR uniqueR scanR eventR inR)))
  where
    0 matchedSite : renameForward (literalSiteMap sites) (birthSite eventL) = birthSite eventR
    matchedSite = trans (sym (birthSiteMoved (renameForward (literalSiteMap sites)) (eventChildGeneration eventL))) (cong generationBirthOrdinal moved)

    0 reverseSite : renameBackward (literalSiteMap sites) (birthSite eventR) = birthSite eventL
    reverseSite = trans (cong (renameBackward (literalSiteMap sites)) (sym matchedSite)) (renameLeftInverse (literalSiteMap sites) (birthSite eventL))

    0 mappedParent : renameForward (literalSiteMap sites) (birthSite eventL) = birthSite eventR -> eventParent eventL = eventParent eventR
    mappedParent sameSite = case siteBirthRow scanL scanR capR noCloseR (renameForward (literalSiteMap sites)) (locatedPeer sites) eventL inL of
      (peer ** (found, _, parent, _, mapped)) => trans (sym parent)
        (cong eventParent (nativeFiniteResolveRow birthSite (nativeBirthOrdinalsDistinct scanR) found inR
          (trans (sym (cong generationBirthOrdinal mapped))
            (trans (birthSiteMoved (renameForward (literalSiteMap sites)) (eventChildGeneration eventL)) sameSite))))

    0 sameCount : eventParent eventL = eventParent eventR ->
      length (earlierNativeBirths ne eventL eventsL) = length (earlierNativeBirths ne eventR eventsR)
    sameCount parent = equallyManyAtSites (literalSiteMap sites) (earlierNativeBirths ne eventL eventsL) (earlierNativeBirths ne eventR eventsR)
      (distinctAfterFilter (isEarlierOfParent ne eventL) birthSite eventsL (nativeBirthOrdinalsDistinct scanL))
      (distinctAfterFilter (isEarlierOfParent ne eventR) birthSite eventsR (nativeBirthOrdinalsDistinct scanR))
      (earlierRowImage scanL scanR capR noCloseR (renameForward (literalSiteMap sites)) (locatedPeer sites) localL eventL eventR inL parent matchedSite)
      (earlierRowImage scanR scanL capL noCloseL (renameBackward (literalSiteMap sites)) (locatedPeerBack sites) localR eventR eventL inR (sym parent) reverseSite)

||| In the original retained roster, physically different sibling births
||| consume distinct local positions in that same order. No global child
||| order or absence of earlier closed parent episodes is needed.
export
0 retainedSiblingPositionsIncrease :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  AlignedTransitions name key world error value ne ke tape -> UniqueRawNameInsertions name key world error value ne ke tape ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex tape index events ->
  (a, b : RegistrationEvent name key world error value) -> Elem a events -> Elem b events ->
  eventParent a = eventParent b -> LT (birthSite a) (birthSite b) -> LT (eventChildPosition a) (eventChildPosition b)
retainedSiblingPositionsIncrease {name} {key} {world} {error} {value} {ne} {events} aligned unique scanned a b inA inB parents earlier =
  replace {p = \pair => LT (fst pair) (snd pair)}
    (cong2 (,) (trans (lengthMap {f = birthSite} (earlierNativeBirths ne a events))
      (sym (retainedPositionCountsEarlier aligned unique scanned a inA)))
      (trans (lengthMap {f = birthSite} (earlierNativeBirths ne b events))
      (sym (retainedPositionCountsEarlier aligned unique scanned b inB))))
    (nativeFiniteLengthBound (birthSite a :: map birthSite (earlierNativeBirths ne a events))
      (map birthSite (earlierNativeBirths ne b events))
      (UniqueCons noSelf (distinctAfterFilter (isEarlierOfParent ne a) birthSite events (nativeBirthOrdinalsDistinct scanned)))
      (distinctAfterFilter (isEarlierOfParent ne b) birthSite events (nativeBirthOrdinalsDistinct scanned)) cover)
  where
    0 noSelf : Elem (birthSite a) (map birthSite (earlierNativeBirths ne a events)) -> Void
    noSelf duplicate = case readMapped birthSite (earlierNativeBirths ne a events) duplicate of
      (row ** (exists, same)) => case readFilter (isEarlierOfParent ne a) events exists of
        (_, observed) => succNotLTEpred (replace {p = \at => LT at (birthSite a)} same (snd (reflectEarlier ne a row observed)))

    0 cover : (site : Nat) -> Elem site (birthSite a :: map birthSite (earlierNativeBirths ne a events)) ->
      Elem site (map birthSite (earlierNativeBirths ne b events))
    cover _ Here = elemMap birthSite (putFilter (isEarlierOfParent ne b) events inA (proveEarlier ne b a parents earlier))
    cover site (There before) = case readMapped birthSite (earlierNativeBirths ne a events) before of
      (row ** (within, at)) => case readFilter (isEarlierOfParent ne a) events within of
        (found, earlierA) => case reflectEarlier ne a row earlierA of
          (parent, precedes) => replace {p = \n => Elem n (map birthSite (earlierNativeBirths ne b events))} at
            (elemMap birthSite (putFilter (isEarlierOfParent ne b) events found
              (proveEarlier ne b row (trans parent parents) (transitive precedes (lteSuccLeft earlier)))))
