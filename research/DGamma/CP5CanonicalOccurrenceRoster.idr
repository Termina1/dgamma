module DGamma.CP5CanonicalOccurrenceRoster

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCatalogRoster
import DGamma.CP5CanonicalCursor
import DGamma.CP4SupportQuiescence
import DGamma.CP5ConfluenceLocalDiamondSpike

import DGamma.CP5CanonicalEpisodeRoster
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch


import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R65ActiveRow


import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.Metatheory

import Data.List
import Data.List.Elem
import Data.Nat
import Data.Nat.Order.Properties

import Decidable.Equality

%default total
%unbound_implicits off

public export
data SlotRole : Type -> Type where
  RootInputSlot : {name : Type} -> SlotRole name
  GeneratedControlSlot : {name : Type} -> SlotRole name
  RegistrationSlot : {name : Type} -> (parent : name) -> (position : Nat) -> SlotRole name
  ActivationSlot : {name : Type} -> (supportPosition : Nat) -> SlotRole name

public export
record GuardSlot (name, key, world, error : Type) (value : key -> Type) where
  constructor MkGuardSlot
  slotRole : SlotRole name
  slotRank : Nat
  slotAction : Action name key value world error

||| Input and lifecycle rosters of the same original pair. No search labels,
||| rank choices, or candidate-order equality are supplied independently.
public export
record CommonGuardRoster {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {initial, endL, endR : SystemState name key value world error}
  {left : Transitions initial endL} {right : Transitions initial endR}
  (inputs : SameOrchestrationModuloGenerated ne ke left right) where
  constructor MkCommonGuardRoster
  0 orchestrationSlots : GuardInputRoster ne ke left right inputs
  0 lifecycleSlots : PairedActivationRoster inputs

export
0 commonGuardRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> NativeEpisodeInputs protocol inputs -> CommonGuardRoster inputs
commonGuardRoster ne ke protocol left right inputs native = MkCommonGuardRoster
  (guardInputRoster ne left right inputs (nativeMatched native)) (pairedActivationRoster ne ke protocol left inputs native)

private
supportPosition : {name : Type} -> (ne : DecEq name) -> (actor : name) -> List name -> Nat
supportPosition ne actor [] = Z
supportPosition ne actor (head :: tail) = case decEq @{ne} actor head of
  Yes _ => Z
  No _ => S (supportPosition ne actor tail)

private
sameName : {name : Type} -> (ne : DecEq name) -> (a, b : name) -> Bool
sameName ne a b = case decEq @{ne} a b of
  Yes _ => True
  No _ => False

private
controlParent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> RegistrationGeneration name -> List (RegistrationEvent name key world error value) -> Maybe name
controlParent ne stamp [] = Nothing
controlParent ne stamp (event :: tail) = case decEq @{ne} (generationName stamp) (eventChild event) of
  No _ => controlParent ne stamp tail
  Yes _ => case decEq (generationBirthOrdinal stamp) (generationBirthOrdinal (eventChildGeneration event)) of
    No _ => controlParent ne stamp tail
    Yes _ => Just (eventParent event)

private
0 collectActivations : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (support : List name) -> ((actor : name) -> Elem actor support -> PairedSupportedActivation inputs actor) ->
  Nat -> List (GuardSlot name key world error value)
collectActivations [] _ _ = []
collectActivations {inputs} (actor :: tail) physical position =
  map (MkGuardSlot (ActivationSlot position) (S position))
    (activationWord (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
      (componentProgram (activationComponent (physical actor Here)))) ++
  collectActivations tail (\other, later => physical other (There later)) (S position)

private
birthEntry : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  List name -> RegistrationEvent name key world error value -> GuardSlot name key world error value
birthEntry ne ordered event = MkGuardSlot (RegistrationSlot (eventParent event) (eventChildPosition event))
  (S (supportPosition ne (eventParent event) ordered)) (OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event))

private
controlEntry : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  List (RegistrationEvent name key world error value) -> List name -> (Bool, RegistrationGeneration name) -> GuardSlot name key world error value
controlEntry {name} {key} {world} {error} {value} ne available ordered (kind, stamp) = MkGuardSlot GeneratedControlSlot
  (case controlParent ne stamp available of
     Nothing => S (length ordered)
     Just parent => S (supportPosition ne parent ordered))
  (generatedOrchestrationAction name key world error value kind (generationName stamp))

||| Flatten into one common named occurrence alphabet in the right reference
||| namespace. Root order and A9 control order occupy separate chains.
||| Support positions provide preferred ranks; the list positions are fixed
||| ties, not the physical order prescribed to the evaluator.
export
0 commonGuardSlots : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  CommonGuardRoster inputs -> List (GuardSlot name key world error value)
commonGuardSlots {name} {key} {world} {error} {value} ne {right} {inputs} (MkCommonGuardRoster orchestration activation) =
  flatten (rightChronology (retainedBirthChronologies orchestration))
    (orderedSupportNames (rosterSupportOrder activation)) (rosterActivation activation)
  where
    0 flatten : (births : List (RegistrationEvent name key world error value)) -> (support : List name) ->
      ((actor : name) -> Elem actor support -> PairedSupportedActivation inputs actor) -> List (GuardSlot name key world error value)
    flatten births support physical = map (MkGuardSlot RootInputSlot 0) (rootProjection ne right) ++
      map (controlEntry ne births (map (renameForward (currentNameBijection (endpointRenaming inputs))) support))
        (retainedControlWord ne (birthStamps births) id (l3r13ControlRoster ne 0 [] right)) ++
      map (birthEntry ne (map (renameForward (currentNameBijection (endpointRenaming inputs))) support)) births ++
      collectActivations support physical 0

public export
slotAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  List (GuardSlot name key world error value) -> Nat -> Maybe (GuardSlot name key world error value)
slotAt [] _ = Nothing
slotAt (head :: _) Z = Just head
slotAt (_ :: rest) (S n) = slotAt rest n

public export
numberSlots : (start, count : Nat) -> List Nat
numberSlots start Z = []
numberSlots start (S n) = start :: numberSlots (S start) n

private
0 slotLowerBound : (start, count : Nat) -> {n : Nat} -> Elem n (numberSlots start count) -> LTE start n
slotLowerBound start Z none = void (uninhabited none)
slotLowerBound start (S count) Here = reflexive
slotLowerBound start (S count) (There later) = lteSuccLeft (slotLowerBound (S start) count later)

export
0 numberSlotsDistinct : (start, count : Nat) -> UniqueKeys (numberSlots start count)
numberSlotsDistinct start Z = UniqueNil
numberSlotsDistinct start (S count) = UniqueCons (\occurs => succNotLTEpred (slotLowerBound (S start) count occurs))
  (numberSlotsDistinct (S start) count)

public export
slotPriority : {name, key, world, error : Type} -> {value : key -> Type} -> List (GuardSlot name key world error value) -> Nat -> Nat
slotPriority roster n = case slotAt roster n of
  Nothing => 0
  Just row => slotRank row

||| Only for the nonempty list interface: the fallback is itself a real
||| roster action. Permutation completeness ensures IDs never use it.
public export
slotLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  Nat -> Action name key value world error
slotLabel first rest n = case slotAt (first :: rest) n of
  Nothing => slotAction first
  Just row => slotAction row

public export
data InputChain = RootChain | A9Chain

private
chainRole : {name : Type} -> InputChain -> SlotRole name -> Bool
chainRole RootChain RootInputSlot = True
chainRole A9Chain GeneratedControlSlot = True
chainRole _ _ = False

public export
inInputChain : {name, key, world, error : Type} -> {value : key -> Type} ->
  InputChain -> List (GuardSlot name key world error value) -> Nat -> Bool
inInputChain chain roster n = case slotAt roster n of
  Nothing => False
  Just row => chainRole chain (slotRole row)

private
birthScope : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  Action name key value world error -> Action name key value world error -> Bool
birthScope ne (OInsert earlier _ _) (OInsert _ Root _) = False
birthScope ne (OInsert earlier _ _) (OInsert _ (ChildOf parent) _) = sameName ne earlier parent
birthScope ne (OInsert earlier _ _) other = sameName ne earlier (actionOwner other)
birthScope ne _ _ = False

private
localSlotEdge : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (beforeID, afterID : Nat) -> Maybe (GuardSlot name key world error value) -> Maybe (GuardSlot name key world error value) -> Bool
localSlotEdge ne beforeID afterID (Just earlier) (Just later) =
  birthScope ne (slotAction earlier) (slotAction later) || localOrder (slotRole earlier) (slotRole later)
  where
    localOrder : SlotRole name -> SlotRole name -> Bool
    localOrder (ActivationSlot i) (ActivationSlot j) = case decEq i j of
      Yes _ => lt beforeID afterID
      No _ => False
    localOrder (RegistrationSlot parent i) (RegistrationSlot other j) = sameName ne parent other && lt i j
    localOrder _ _ = False
localSlotEdge _ _ _ _ _ = False

||| Two input chains, actual raw-name birth scope under unique insertions,
||| parent-local registration order and program-local advances. No orientation
||| is imposed between unrelated complete uses of a key; native checking
||| decides its effective declaration availability at each cut.
public export
guardRosterEdge : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> List (GuardSlot name key world error value) -> Nat -> Nat -> Bool
guardRosterEdge ne roster i j =
  (lt i j && inInputChain RootChain roster i && inInputChain RootChain roster j) ||
  (lt i j && inInputChain A9Chain roster i && inInputChain A9Chain roster j) ||
  localSlotEdge ne i j (slotAt roster i) (slotAt roster j)

private
0 inputEdge : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (roster : List (GuardSlot name key world error value)) -> (kind : InputChain) -> (i, j : Nat) -> LT i j ->
  inInputChain kind roster i = True -> inInputChain kind roster j = True -> guardRosterEdge ne roster i j = True
inputEdge ne roster RootChain i j smaller sameI sameJ = rewrite LteIslte (S i) j smaller in rewrite sameI in rewrite sameJ in Refl
inputEdge ne roster A9Chain i j smaller sameI sameJ = rewrite LteIslte (S i) j smaller in rewrite sameI in rewrite sameJ in
  ensure (inInputChain RootChain roster i && inInputChain RootChain roster j)
  where
    0 ensure : (rootEarlier : Bool) -> (rootEarlier || True) = True
    ensure False = Refl
    ensure True = Refl

private
0 strictBefore : (first, next : Nat) -> Not (first = next) -> Not (LT next first) -> LT first next
strictBefore first next distinct backward = case isLT first next of
  Yes witnessed => witnessed
  No absent => void (distinct (lteNotLtEq first next (notLTImpliesGTE backward) absent))

public export
chainSlots : {name, key, world, error : Type} -> {value : key -> Type} ->
  InputChain -> List (GuardSlot name key world error value) -> List Nat -> List Nat
chainSlots kind roster = filter (inInputChain kind roster)

private
data Increasing : List Nat -> Type where
  IncreasingEnd : Increasing []
  IncreasingStep : {head : Nat} -> {tail : List Nat} -> ((x : Nat) -> Elem x tail -> LT head x) -> Increasing tail -> Increasing (head :: tail)

private
0 splitFiltered : (test : Nat -> Bool) -> {x : Nat} -> (word : List Nat) -> Elem x (filter test word) ->
  (Elem x word, test x = True)
splitFiltered test [] none = void (uninhabited none)
splitFiltered test (head :: tail) member with (test head) proof kept
  splitFiltered test (head :: tail) Here | True = (Here, kept)
  splitFiltered test (head :: tail) (There later) | True = case splitFiltered test tail later of
    (there, exact) => (There there, exact)
  splitFiltered test (head :: tail) member | False = case splitFiltered test tail member of
    (there, exact) => (There there, exact)

private
0 keepFiltered : (test : Nat -> Bool) -> {x : Nat} -> (word : List Nat) -> Elem x word -> test x = True -> Elem x (filter test word)
keepFiltered test (head :: tail) Here kept = rewrite kept in Here
keepFiltered test (head :: tail) (There later) kept with (test head)
  keepFiltered test (head :: tail) (There later) kept | True = There (keepFiltered test tail later kept)
  keepFiltered test (head :: tail) (There later) kept | False = keepFiltered test tail later kept

private
0 inputChainIncreasing : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (roster : List (GuardSlot name key world error value)) -> (kind : InputChain) -> (word : List Nat) ->
  UniqueKeys word -> Chronology (guardRosterEdge ne roster) word -> Increasing (chainSlots kind roster word)
inputChainIncreasing ne roster kind [] _ _ = IncreasingEnd
inputChainIncreasing ne roster kind (head :: tail) (UniqueCons fresh remaining) (ChronologyStep ready ordered) =
  go (inInputChain kind roster head) Refl (inputChainIncreasing ne roster kind tail remaining ordered)
  where
    0 go : (kept : Bool) -> inInputChain kind roster head = kept -> Increasing (chainSlots kind roster tail) ->
      Increasing (chainSlots kind roster (head :: tail))
    go False exact rest = rewrite exact in rest
    go True exact rest = rewrite exact in IncreasingStep next rest
      where
        0 next : (x : Nat) -> Elem x (chainSlots kind roster tail) -> LT head x
        next x member = case splitFiltered (inInputChain kind roster) tail member of
          (found, yes) => strictBefore head x (\eq => fresh (replace {p = \n => Elem n tail} (sym eq) found))
            (\backward => absurd (trans (sym (ready x (There found))) (inputEdge ne roster kind x head backward yes exact)))

private
0 filterIncreasing : (test : Nat -> Bool) -> (word : List Nat) -> Increasing word -> Increasing (filter test word)
filterIncreasing test [] _ = IncreasingEnd
filterIncreasing test (head :: tail) (IncreasingStep before next) with (test head)
  filterIncreasing test (head :: tail) (IncreasingStep before next) | False = filterIncreasing test tail next
  filterIncreasing test (head :: tail) (IncreasingStep before next) | True =
    IncreasingStep (\x, member => before x (fst (splitFiltered test tail member))) (filterIncreasing test tail next)

private
0 slotsIncreasing : (start, count : Nat) -> Increasing (numberSlots start count)
slotsIncreasing start Z = IncreasingEnd
slotsIncreasing start (S n) = IncreasingStep (\_, member => slotLowerBound (S start) n member) (slotsIncreasing (S start) n)

private
0 boundByHead : {head, x : Nat} -> {tail : List Nat} ->
  ((n : Nat) -> Elem n tail -> LT head n) -> Elem x (head :: tail) -> LTE head x
boundByHead before Here = reflexive
boundByHead before (There later) = lteSuccLeft (before _ later)

private
0 lowerIsDifferent : {x, y : Nat} -> LT x y -> Not (x = y)
lowerIsDifferent earlier Refl = succNotLTEpred earlier

private
0 beneathHead : {x, head : Nat} -> {tail : List Nat} -> Not (head = x) -> Elem x (head :: tail) -> Elem x tail
beneathHead distinct Here = void (distinct Refl)
beneathHead _ (There later) = later

private
0 increasingSetUnique : {xs, ys : List Nat} -> Increasing xs -> Increasing ys -> SameVertices xs ys -> xs = ys
increasingSetUnique IncreasingEnd IncreasingEnd _ = Refl
increasingSetUnique IncreasingEnd (IncreasingStep {head} _ _) same = void (uninhabited (snd (same head) Here))
increasingSetUnique (IncreasingStep {head} _ _) IncreasingEnd same = void (uninhabited (fst (same head) Here))
increasingSetUnique (IncreasingStep {head = a} {tail = xs} earlierL tailL)
  (IncreasingStep {head = b} {tail = ys} earlierR tailR) same =
  cong2 (::) heads (increasingSetUnique tailL tailR tails)
  where
    0 heads : a = b
    heads = antisymmetric (boundByHead earlierL (snd (same b) Here)) (boundByHead earlierR (fst (same a) Here))

    0 tails : SameVertices xs ys
    tails n = (\here => beneathHead (\eq => lowerIsDifferent (earlierL n here) (trans heads eq)) (fst (same n) (There here)),
      \here => beneathHead (\eq => lowerIsDifferent (earlierR n here) (trans (sym heads) eq)) (snd (same n) (There here)))

private
0 filterSameVertices : (test : Nat -> Bool) -> (xs, ys : List Nat) -> SameVertices xs ys ->
  SameVertices (filter test xs) (filter test ys)
filterSameVertices test xs ys same n = (forward, back)
  where
    0 forward : Elem n (filter test xs) -> Elem n (filter test ys)
    forward member = case splitFiltered test xs member of
      (slot, yes) => keepFiltered test ys (fst (same n) slot) yes
    0 back : Elem n (filter test ys) -> Elem n (filter test xs)
    back member = case splitFiltered test ys member of
      (slot, yes) => keepFiltered test xs (snd (same n) slot) yes

||| Every guard-admitted permutation keeps each projected input word in its
||| exact original slot order. Equal actions at different slots cannot be
||| collapsed, and the proof does not order one chain against the other.
export
0 preservesInputChain : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (roster : List (GuardSlot name key world error value)) -> (kind : InputChain) ->
  (word : List Nat) -> Reorders (numberSlots 0 (length roster)) word -> Chronology (guardRosterEdge ne roster) word ->
  chainSlots kind roster (numberSlots 0 (length roster)) = chainSlots kind roster word
preservesInputChain ne roster kind word permutation chronology = increasingSetUnique
  (filterIncreasing (inInputChain kind roster) (numberSlots 0 (length roster)) (slotsIncreasing 0 (length roster)))
  (inputChainIncreasing ne roster kind word (reordersUnique permutation (numberSlotsDistinct 0 (length roster))) chronology)
  (filterSameVertices (inInputChain kind roster) (numberSlots 0 (length roster)) word (reordersSameVertices permutation))

private
0 entriesAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (earlier, later : List (GuardSlot name key world error value)) ->
  WordCatalogEntries protocol (map slotAction earlier) -> WordCatalogEntries protocol (map slotAction later) ->
  WordCatalogEntries protocol (map slotAction (earlier ++ later))
entriesAppend [] _ _ rhs = rhs
entriesAppend (_ :: rest) later (here, tail) rhs = (here, entriesAppend rest later tail rhs)

private
0 rootHasNoCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) ->
  (cut : SystemState name key value world error) -> (action : Action name key value world error) -> rootCommand ne cut action = True ->
  ActionCatalogEntries protocol action
rootHasNoCatalog protocol ne cut (OInsert _ Root _) _ = ()
rootHasNoCatalog protocol ne cut (OInsert _ (ChildOf _) _) Refl impossible
rootHasNoCatalog protocol ne cut (ORetire _) _ = ()
rootHasNoCatalog protocol ne cut (ORemove _) _ = ()
rootHasNoCatalog protocol ne cut (LBegin _) Refl impossible
rootHasNoCatalog protocol ne cut (LAdvance _) Refl impossible
rootHasNoCatalog protocol ne cut (LDivert _) Refl impossible
rootHasNoCatalog protocol ne cut (LLeave _) Refl impossible
rootHasNoCatalog protocol ne cut (LUnload _) Refl impossible

private
0 rootCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) ->
  {first, end : SystemState name key value world error} -> (trace : Transitions first end) ->
  WordCatalogEntries protocol (map slotAction (map (MkGuardSlot RootInputSlot 0) (rootProjection ne trace)))
rootCatalog protocol ne NoTransitions = ()
rootCatalog protocol ne (MoreTransitions {first} step rest) with (rootCommand ne first (transitionAction step)) proof observed
  rootCatalog protocol ne (MoreTransitions step rest) | False = rootCatalog protocol ne rest
  rootCatalog protocol ne (MoreTransitions {first} step rest) | True =
    (rootHasNoCatalog protocol ne first (transitionAction step) observed, rootCatalog protocol ne rest)

private
0 controlCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) ->
  (births : List (RegistrationEvent name key world error value)) -> (support : List name) ->
  (read : List (Bool, RegistrationGeneration name)) ->
  WordCatalogEntries protocol (map slotAction (map (controlEntry ne births support) read))
controlCatalog protocol ne births support [] = ()
controlCatalog protocol ne births support ((False, _) :: rest) = ((), controlCatalog protocol ne births support rest)
controlCatalog protocol ne births support ((True, _) :: rest) = ((), controlCatalog protocol ne births support rest)

private
0 generatedBirthCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) -> (support : List name) ->
  (births : List (RegistrationEvent name key world error value)) ->
  ((event : RegistrationEvent name key world error value) -> Elem event births -> List (CatalogEntry protocol (eventComponent event))) ->
  WordCatalogEntries protocol (map slotAction (map (birthEntry ne support) births))
generatedBirthCatalog protocol ne support [] permit = ()
generatedBirthCatalog protocol ne support (event :: rest) permit = (permit event Here,
  generatedBirthCatalog protocol ne support rest (\later, member => permit later (There member)))

private
0 yieldCatalog : {name, key, world, error : Type} -> {value : key -> Type} -> {stage : Type} ->
  (protocol : RegistrationProtocol key value world error) -> (position : Nat) -> (actor : name) -> (program : List stage) ->
  WordCatalogEntries protocol (map slotAction (map (MkGuardSlot (ActivationSlot position) (S position)) (yieldWord actor program)))
yieldCatalog protocol position actor [] = ()
yieldCatalog protocol position actor (_ :: rest) = ((), yieldCatalog protocol position actor rest)

private
0 activationCatalog : {name, key, world, error : Type} -> {value : key -> Type} -> {stage : Type} ->
  (protocol : RegistrationProtocol key value world error) -> (position : Nat) -> (actor : name) -> (program : List stage) ->
  WordCatalogEntries protocol (map slotAction (map (MkGuardSlot (ActivationSlot position) (S position)) (activationWord actor program)))
activationCatalog protocol position actor [] = ((), ((), ()))
activationCatalog protocol position actor (step :: rest) = ((), yieldCatalog protocol position actor (step :: rest))

private
0 episodesCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (support : List name) -> (physical : (actor : name) -> Elem actor support -> PairedSupportedActivation inputs actor) ->
  (position : Nat) -> WordCatalogEntries protocol (map slotAction (collectActivations support physical position))
episodesCatalog protocol [] physical position = ()
episodesCatalog protocol {inputs} (actor :: tail) physical position =
  entriesAppend (map (MkGuardSlot (ActivationSlot position) (S position)) (activationWord
    (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (componentProgram (activationComponent (physical actor Here)))))
    (collectActivations tail (\other, later => physical other (There later)) (S position))
    (activationCatalog protocol position (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
      (componentProgram (activationComponent (physical actor Here))))
    (episodesCatalog protocol tail (\other, later => physical other (There later)) (S position))

||| Every catalog entry for the common alphabet is obtained from the two
||| real registration disciplines. The scanner decides *which birth* has a
||| permit; the candidate's actual Reloading cursor decides *when* to use it.
export
0 commonGuardCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  WordCatalogEntries protocol (map slotAction (commonGuardSlots ne roster))
commonGuardCatalog {name} {key} {world} {error} {value} ne {protocol} {right} {inputs} (MkCommonGuardRoster orchestration activation) capital =
  build (rightChronology (retainedBirthChronologies orchestration)) (orderedSupportNames (rosterSupportOrder activation))
    (rosterActivation activation) (matchedCatalogEntries capital orchestration)
  where
    0 rightSupport : List name -> List name
    rightSupport = map (renameForward (currentNameBijection (endpointRenaming inputs)))

    0 controlRows : List (RegistrationEvent name key world error value) -> List (Bool, RegistrationGeneration name)
    controlRows births = retainedControlWord ne (birthStamps births) id (l3r13ControlRoster ne 0 [] right)

    0 rootPart : List (GuardSlot name key world error value)
    rootPart = map (MkGuardSlot RootInputSlot 0) (rootProjection ne right)

    0 build : (births : List (RegistrationEvent name key world error value)) -> (support : List name) ->
      (physical : (actor : name) -> Elem actor support -> PairedSupportedActivation inputs actor) ->
      ((event : RegistrationEvent name key world error value) -> Elem event births -> List (CatalogEntry protocol (eventComponent event))) ->
      WordCatalogEntries protocol (map slotAction (rootPart ++
        map (controlEntry ne births (rightSupport support)) (controlRows births) ++ map (birthEntry ne (rightSupport support)) births ++
        collectActivations support physical 0))
    build births support physical native = entriesAppend rootPart
      (map (controlEntry ne births (rightSupport support)) (controlRows births) ++
        map (birthEntry ne (rightSupport support)) births ++ collectActivations support physical 0)
      (rootCatalog protocol ne right) (entriesAppend (map (controlEntry ne births (rightSupport support)) (controlRows births))
        (map (birthEntry ne (rightSupport support)) births ++ collectActivations support physical 0)
        (controlCatalog protocol ne births (rightSupport support) (controlRows births))
        (entriesAppend (map (birthEntry ne (rightSupport support)) births) (collectActivations support physical 0)
          (generatedBirthCatalog protocol ne (rightSupport support) births native) (episodesCatalog protocol support physical 0)))

private
0 readSlotCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (slots : List (GuardSlot name key world error value)) ->
  WordCatalogEntries protocol (map slotAction slots) -> (n : Nat) -> {entry : GuardSlot name key world error value} ->
  slotAt slots n = Just entry -> ActionCatalogEntries protocol (slotAction entry)
readSlotCatalog [] _ _ found = void (nothingIsNotJust found)
readSlotCatalog (head :: rest) (current, later) Z found = replace {p = \e => ActionCatalogEntries protocol (slotAction e)}
  (justInjective found) current
readSlotCatalog (_ :: rest) (_, later) (S n) found = readSlotCatalog rest later n found

export
0 catalogueAtID : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (first : GuardSlot name key world error value) ->
  (rest : List (GuardSlot name key world error value)) -> WordCatalogEntries protocol (map slotAction (first :: rest)) ->
  (n : Nat) -> ActionCatalogEntries protocol (slotLabel first rest n)
catalogueAtID {name} {key} {world} {error} {value} protocol first rest catalogue n =
  observe (slotAt (first :: rest) n) Refl
  where
    0 observe : (seen : Maybe (GuardSlot name key world error value)) -> slotAt (first :: rest) n = seen ->
      ActionCatalogEntries protocol (slotLabel first rest n)
    observe Nothing found = rewrite found in fst catalogue
    observe (Just slot) found = rewrite found in readSlotCatalog (first :: rest) catalogue n found

||| A successfully selected action word refers to the same checked native
||| tape and its rank/yield certificates. The two preserved chains are
||| exposed at the selected IDs, not inferred from equal endpoints.
public export
record SelectedFromGuardSlots (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (protocol : RegistrationProtocol key value world error)
  (initial : SystemState name key value world error) (first : GuardSlot name key world error value)
  (rest : List (GuardSlot name key world error value)) (0 empty : bindings (registry initial) = [])
  (0 catalogue : WordCatalogEntries protocol (map slotAction (first :: rest))) where
  constructor MkSelectedFromGuardSlots
  0 selectedFromSlots : LeastCheckedWord (slotPriority (first :: rest))
    (LicensedGuardWord name key world error value protocol ne ke initial (guardRosterEdge ne (first :: rest)) (slotLabel first rest))
    (checkLicensedGuardCandidate ne ke protocol initial empty (guardRosterEdge ne (first :: rest)) (slotLabel first rest)
      (catalogueAtID protocol first rest catalogue)) (allOccurrenceOrders (numberSlots 0 (length (first :: rest))))
  0 keptRootSlots : chainSlots RootChain (first :: rest) (numberSlots 0 (length (first :: rest))) =
    chainSlots RootChain (first :: rest) (selectedWord selectedFromSlots)
  0 keptA9Slots : chainSlots A9Chain (first :: rest) (numberSlots 0 (length (first :: rest))) =
    chainSlots A9Chain (first :: rest) (selectedWord selectedFromSlots)

public export
data CommonCheckedWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> List (GuardSlot name key world error value) -> Type where
  CommonEmptyWord : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {initial : SystemState name key value world error} ->
    (0 quiet : quiet @{ne} @{ke} initial = True) -> (0 healthy : noFailedFibers initial = True) ->
    CommonCheckedWord ne ke protocol initial []
  CommonNonemptyWord : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {initial : SystemState name key value world error} -> {first : GuardSlot name key world error value} ->
    {rest : List (GuardSlot name key world error value)} ->
    {0 empty : bindings (registry initial) = []} -> {0 catalogue : WordCatalogEntries protocol (map slotAction (first :: rest))} ->
    SelectedFromGuardSlots name key world error value ne ke protocol initial first rest empty catalogue ->
    CommonCheckedWord ne ke protocol initial (first :: rest)

private
0 selectFromSlots : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> (0 empty : bindings (registry initial) = []) ->
  (slots : List (GuardSlot name key world error value)) -> WordCatalogEntries protocol (map slotAction slots) ->
  Maybe (CommonCheckedWord ne ke protocol initial slots)
selectFromSlots ne ke protocol initial empty [] _ = case decEq (quiet @{ne} @{ke} initial) True of
  No _ => Nothing
  Yes quietEnd => case decEq (noFailedFibers initial) True of
    No _ => Nothing
    Yes healthyEnd => Just (CommonEmptyWord quietEnd healthyEnd)
selectFromSlots {name} {key} {world} {error} {value} ne ke protocol initial empty (first :: rest) catalogue =
  case normalizeLicensedGuardChecked ne ke protocol initial empty (guardRosterEdge ne (first :: rest))
    (slotPriority (first :: rest)) (slotLabel first rest) (catalogueAtID protocol first rest catalogue)
    (numberSlots 0 (length (first :: rest))) of
      NoCheckedWord _ => Nothing
      FoundLeastWord best => Just (CommonNonemptyWord (MkSelectedFromGuardSlots best
        (keeps RootChain best) (keeps A9Chain best)))
  where
    0 keeps : (kind : InputChain) -> (best : LeastCheckedWord (slotPriority (first :: rest))
        (LicensedGuardWord name key world error value protocol ne ke initial (guardRosterEdge ne (first :: rest)) (slotLabel first rest))
        (checkLicensedGuardCandidate ne ke protocol initial empty (guardRosterEdge ne (first :: rest)) (slotLabel first rest)
          (catalogueAtID protocol first rest catalogue)) (allOccurrenceOrders (numberSlots 0 (length (first :: rest))))) ->
      chainSlots kind (first :: rest) (numberSlots 0 (length (first :: rest))) = chainSlots kind (first :: rest) (selectedWord best)
    keeps kind best = preservesInputChain ne (first :: rest) kind (selectedWord best)
      (occurrenceEnumerationSound (numberSlots 0 (length (first :: rest))) (enumerated best))
      (chosenChronology (nativeGuardWord (selectedWitness best)))

||| Joint, deterministic search on the matched reference alphabet. A success
||| contains one actual native disciplined tape with both input orders. This
||| decision does not assert existence, source endpoint agreement, or that
||| checked applicability alone proves Definition 60 on the chosen tape.
export
0 checkCommonGuardRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  Maybe (CommonCheckedWord ne ke protocol initial (commonGuardSlots ne roster))
checkCommonGuardRoster ne ke protocol initial roster capital = selectFromSlots ne ke protocol initial
  (replayInitialEmpty (nativeLeftReplay capital)) (commonGuardSlots ne roster) (commonGuardCatalog ne roster capital)

private
0 readSlotAppend : {a : Type} -> {x : a} -> (xs : List a) -> {ys : List a} -> Elem x (xs ++ ys) -> Either (Elem x xs) (Elem x ys)
readSlotAppend [] member = Right member
readSlotAppend (_ :: _) Here = Left Here
readSlotAppend (_ :: rest) (There later) = case readSlotAppend rest later of
  Left start => Left (There start)
  Right end => Right end

private
0 sourceOfMap : {a, b : Type} -> (f : a -> b) -> (xs : List a) -> {y : b} -> Elem y (map f xs) ->
  (x : a ** (Elem x xs, f x = y))
sourceOfMap f [] none = void (uninhabited none)
sourceOfMap f (head :: _) Here = (head ** (Here, Refl))
sourceOfMap f (_ :: rest) (There later) = case sourceOfMap f rest later of
  (x ** (member, exact)) => (x ** (There member, exact))

private
0 activationSlotOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (support : List name) -> (physical : (actor : name) -> Elem actor support -> PairedSupportedActivation inputs actor) ->
  (position : Nat) -> {slot : GuardSlot name key world error value} -> Elem slot (collectActivations support physical position) ->
  ActionOccurs (slotAction slot) right
activationSlotOrigin [] physical position none = void (uninhabited none)
activationSlotOrigin {name} {key} {world} {error} {value} {inputs} {right} (actor :: tail) physical position {slot} member =
  fromCase (readSlotAppend (map (MkGuardSlot (ActivationSlot position) (S position))
    (activationWord (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
      (componentProgram (activationComponent (physical actor Here))))) member)
  where
    0 fromCase : Either (Elem slot (map (MkGuardSlot (ActivationSlot position) (S position))
      (activationWord (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
        (componentProgram (activationComponent (physical actor Here))))))
      (Elem slot (collectActivations tail (\other, later => physical other (There later)) (S position))) -> ActionOccurs (slotAction slot) right
    fromCase (Left found) = case sourceOfMap (MkGuardSlot (ActivationSlot position) (S position))
        (activationWord (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
          (componentProgram (activationComponent (physical actor Here)))) found of
      (_ ** (slotMember, exact)) => replace {p = \e => ActionOccurs (slotAction e) right} exact
        (nativeSubwordMember (rightPhysicalActivation (physical actor Here)) slotMember)
    fromCase (Right later) = activationSlotOrigin tail (\other, there => physical other (There there)) (S position) later

private
0 readFlattenedOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (births : List (RegistrationEvent name key world error value)) -> (support : List name) ->
  (physical : (actor : name) -> Elem actor support -> PairedSupportedActivation inputs actor) ->
  ((event : RegistrationEvent name key world error value) -> Elem event births -> L3R22RetainedCut ne right event) ->
  {slot : GuardSlot name key world error value} ->
  Elem slot (map (MkGuardSlot RootInputSlot 0) (rootProjection ne right) ++
    map (controlEntry ne births (map (renameForward (currentNameBijection (endpointRenaming inputs))) support))
      (retainedControlWord ne (birthStamps births) id (l3r13ControlRoster ne 0 [] right)) ++
    map (birthEntry ne (map (renameForward (currentNameBijection (endpointRenaming inputs))) support)) births ++
    collectActivations support physical 0) -> ActionOccurs (slotAction slot) right
readFlattenedOrigin {name} {key} {world} {error} {value} ne {right} {inputs} births support physical native {slot} member =
  case readSlotAppend rootPart member of
    Left first => case sourceOfMap (MkGuardSlot RootInputSlot 0) (rootProjection ne right) first of
      (_ ** (actual, exact)) => move exact (rootProjectionOccurs ne right actual)
    Right rest => case readSlotAppend controlPart rest of
      Left control => case sourceOfMap (controlEntry ne births referenceSupport) controlRows control of
        (row ** (actual, exact)) => move exact (controlSource row actual)
      Right later => case readSlotAppend birthPart later of
        Left birth => case sourceOfMap (birthEntry ne referenceSupport) births birth of
          (event ** (appears, exact)) => move exact (retainedBirthActionOccurs (native event appears))
        Right next => activationSlotOrigin support physical 0 next
  where
    0 referenceSupport : List name
    referenceSupport = map (renameForward (currentNameBijection (endpointRenaming inputs))) support
    0 controlRows : List (Bool, RegistrationGeneration name)
    controlRows = retainedControlWord ne (birthStamps births) id (l3r13ControlRoster ne 0 [] right)
    0 rootPart : List (GuardSlot name key world error value)
    rootPart = map (MkGuardSlot RootInputSlot 0) (rootProjection ne right)
    0 controlPart : List (GuardSlot name key world error value)
    controlPart = map (controlEntry ne births referenceSupport) controlRows
    0 birthPart : List (GuardSlot name key world error value)
    birthPart = map (birthEntry ne referenceSupport) births

    0 move : {actual : GuardSlot name key world error value} -> actual = slot -> ActionOccurs (slotAction actual) right -> ActionOccurs (slotAction slot) right
    move exact found = replace {p = \e => ActionOccurs (slotAction e) right} exact found

    0 controlSource : (row : (Bool, RegistrationGeneration name)) -> Elem row controlRows ->
      ActionOccurs (slotAction (controlEntry ne births referenceSupport row)) right
    controlSource (kind, stamp) appears = retainedControlActionOccurs ne right (birthStamps births) appears

||| Every slot label in the common alphabet has an authentic right original
||| occurrence. The lookup is by slot membership, so repeated commands are
||| not silently collapsed to a single input choice.
export
0 commonGuardSlotOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> {slot : GuardSlot name key world error value} ->
  Elem slot (commonGuardSlots ne roster) -> ActionOccurs (slotAction slot) right
commonGuardSlotOrigin {name} {key} {world} {error} {value} ne {right} (MkCommonGuardRoster orchestration activation) member =
  readFlattenedOrigin ne (rightChronology (retainedBirthChronologies orchestration))
    (orderedSupportNames (rosterSupportOrder activation)) (rosterActivation activation) birthOrigin member
  where
    0 birthOrigin : (event : RegistrationEvent name key world error value) ->
      Elem event (rightChronology (retainedBirthChronologies orchestration)) -> L3R22RetainedCut ne right event
    birthOrigin event present = case rightGuardBirthAt orchestration event present of
      (_ ** (_, actual, _)) => actual

private
0 unpackSuccessorSlots : (start, count : Nat) -> {n : Nat} ->
  Elem (S n) (numberSlots (S start) count) -> Elem n (numberSlots start count)
unpackSuccessorSlots start Z none = void (uninhabited none)
unpackSuccessorSlots start (S n) Here = Here
unpackSuccessorSlots start (S count) (There later) = There (unpackSuccessorSlots (S start) count later)

||| A roster member is always in bounds; `slotLabel`'s arbitrary total
||| outside-the-domain branch cannot be selected by the native search.
export
0 readNumberedSlot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (slots : List (GuardSlot name key world error value)) -> (n : Nat) -> Elem n (numberSlots 0 (length slots)) ->
  (slot : GuardSlot name key world error value ** (Elem slot slots, slotAt slots n = Just slot))
readNumberedSlot [] n none = void (uninhabited none)
readNumberedSlot (first :: rest) Z member = (first ** (Here, Refl))
readNumberedSlot (first :: rest) (S n) (There later) = case readNumberedSlot rest n (unpackSuccessorSlots 0 (length rest) later) of
  (slot ** (present, exact)) => (slot ** (There present, exact))

private
0 yieldWordOwner : {name, key, world, error : Type} -> {value : key -> Type} -> {stage : Type} ->
  (actor : name) -> (program : List stage) -> {action : Action name key value world error} ->
  Elem action (yieldWord actor program) -> actionOwner action = actor
yieldWordOwner actor [] none = void (uninhabited none)
yieldWordOwner actor (_ :: _) Here = Refl
yieldWordOwner actor (_ :: tail) (There later) = yieldWordOwner actor tail later

private
0 activationWordOwner : {name, key, world, error : Type} -> {value : key -> Type} -> {stage : Type} ->
  (actor : name) -> (program : List stage) -> {action : Action name key value world error} ->
  Elem action (activationWord actor program) -> actionOwner action = actor
activationWordOwner actor [] Here = Refl
activationWordOwner {name} {key} {world} {error} {value} actor [] (There later) = oneAdvance later
  where
    0 oneAdvance : {a : Action name key value world error} -> Elem a [LAdvance actor] -> actionOwner a = actor
    oneAdvance Here = Refl
    oneAdvance (There none) = void (uninhabited none)
activationWordOwner actor (_ :: _) Here = Refl
activationWordOwner actor (head :: tail) (There later) = yieldWordOwner actor (head :: tail) later

private
0 activationEntryActive : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (support : List name) -> (physical : (actor : name) -> Elem actor support -> PairedSupportedActivation inputs actor) ->
  ((actor : name) -> Elem actor support -> L3R65ActiveRow ne endR (renameForward (currentNameBijection (endpointRenaming inputs)) actor)) ->
  (position : Nat) -> {slot : GuardSlot name key world error value} -> Elem slot (collectActivations support physical position) ->
  L3R65ActiveRow ne endR (actionOwner (slotAction slot))
activationEntryActive [] physical active position none = void (uninhabited none)
activationEntryActive {inputs} {ne} {endR} (actor :: tail) physical active position {slot} member =
  case readSlotAppend (map (MkGuardSlot (ActivationSlot position) (S position))
     (activationWord reference (componentProgram (activationComponent (physical actor Here))))) member of
    Left first => case sourceOfMap (MkGuardSlot (ActivationSlot position) (S position))
      (activationWord reference (componentProgram (activationComponent (physical actor Here)))) first of
        (action ** (actual, exact)) => replace {p = L3R65ActiveRow ne endR}
          (trans (sym (activationWordOwner reference (componentProgram (activationComponent (physical actor Here))) actual))
            (cong (actionOwner . slotAction) exact)) (active actor Here)
    Right next => activationEntryActive tail (\other, later => physical other (There later)) (\other, later => active other (There later)) (S position) next
  where
    0 reference : name
    reference = renameForward (currentNameBijection (endpointRenaming inputs)) actor

private
0 controlRosterNotLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (births : List (RegistrationEvent name key world error value)) -> (support : List name) ->
  (row : (Bool, RegistrationGeneration name)) -> isLifecycleAction (slotAction (controlEntry ne births support row)) = False
controlRosterNotLife ne births support (False, _) = Refl
controlRosterNotLife ne births support (True, _) = Refl

private
0 flattenedLifecycleActive : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (births : List (RegistrationEvent name key world error value)) -> (support : List name) ->
  (physical : (actor : name) -> Elem actor support -> PairedSupportedActivation inputs actor) ->
  ((actor : name) -> Elem actor support -> L3R65ActiveRow ne endR (renameForward (currentNameBijection (endpointRenaming inputs)) actor)) ->
  {slot : GuardSlot name key world error value} ->
  Elem slot (map (MkGuardSlot RootInputSlot 0) (rootProjection ne right) ++
    map (controlEntry ne births (map (renameForward (currentNameBijection (endpointRenaming inputs))) support))
      (retainedControlWord ne (birthStamps births) id (l3r13ControlRoster ne 0 [] right)) ++
    map (birthEntry ne (map (renameForward (currentNameBijection (endpointRenaming inputs))) support)) births ++
    collectActivations support physical 0) -> isLifecycleAction (slotAction slot) = True ->
  L3R65ActiveRow ne endR (actionOwner (slotAction slot))
flattenedLifecycleActive {name} {key} {world} {error} {value} ne {right} {inputs} births support physical active {slot} member life =
  case readSlotAppend rootPart member of
    Left first => case sourceOfMap (MkGuardSlot RootInputSlot 0) (rootProjection ne right) first of
      (_ ** (actual, exact)) => conflict exact (rootProjectionOnlyCommands ne right actual)
    Right rest => case readSlotAppend controlPart rest of
      Left control => case sourceOfMap (controlEntry ne births referenceSupport) controlRows control of
        (row ** (_, exact)) => conflict exact (controlRosterNotLife ne births referenceSupport row)
      Right later => case readSlotAppend birthPart later of
        Left birth => case sourceOfMap (birthEntry ne referenceSupport) births birth of
          (_ ** (_, exact)) => conflict exact Refl
        Right next => activationEntryActive support physical active 0 next
  where
    0 referenceSupport : List name
    referenceSupport = map (renameForward (currentNameBijection (endpointRenaming inputs))) support
    0 controlRows : List (Bool, RegistrationGeneration name)
    controlRows = retainedControlWord ne (birthStamps births) id (l3r13ControlRoster ne 0 [] right)
    0 rootPart : List (GuardSlot name key world error value)
    rootPart = map (MkGuardSlot RootInputSlot 0) (rootProjection ne right)
    0 controlPart : List (GuardSlot name key world error value)
    controlPart = map (controlEntry ne births referenceSupport) controlRows
    0 birthPart : List (GuardSlot name key world error value)
    birthPart = map (birthEntry ne referenceSupport) births
    0 conflict : {actual : GuardSlot name key world error value} -> actual = slot -> isLifecycleAction (slotAction actual) = False ->
      L3R65ActiveRow ne endR (actionOwner (slotAction slot))
    conflict exact notLife = void (absurd (trans (sym (trans (sym (cong (isLifecycleAction . slotAction) exact)) notLife)) life))

||| A lifecycle ID is tied to an actual supported open reference episode,
||| not merely to a once-present raw owner or a discarded activation.
export
0 commonGuardLifecycleActive : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} -> NativeEpisodeInputs protocol inputs ->
  (roster : CommonGuardRoster inputs) -> {slot : GuardSlot name key world error value} ->
  Elem slot (commonGuardSlots ne roster) -> isLifecycleAction (slotAction slot) = True -> L3R65ActiveRow ne endR (actionOwner (slotAction slot))
commonGuardLifecycleActive ne {inputs} native (MkCommonGuardRoster orchestration activation) member life =
  flattenedLifecycleActive ne (rightChronology (retainedBirthChronologies orchestration))
    (orderedSupportNames (rosterSupportOrder activation)) (rosterActivation activation)
    (\actor, present => referenceActiveAtSupport inputs native actor (orderSound (orderedSupportLinearization (rosterSupportOrder activation)) actor present))
    member life
