module DGamma.CP5CanonicalOccurrenceRoster

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalEpisodeRoster
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch


import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R13ControlRoster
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
      map (controlEntry births (map (renameForward (currentNameBijection (endpointRenaming inputs))) support))
        (retainedControlWord ne (birthStamps births) id (l3r13ControlRoster ne 0 [] right)) ++
      map (birthEntry (map (renameForward (currentNameBijection (endpointRenaming inputs))) support)) births ++
      collectActivations support physical 0
      where
        birthEntry : List name -> RegistrationEvent name key world error value -> GuardSlot name key world error value
        birthEntry ordered event = MkGuardSlot (RegistrationSlot (eventParent event) (eventChildPosition event))
          (S (supportPosition ne (eventParent event) ordered)) (OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event))

        controlEntry : List (RegistrationEvent name key world error value) -> List name -> (Bool, RegistrationGeneration name) -> GuardSlot name key world error value
        controlEntry available ordered (kind, stamp) = MkGuardSlot GeneratedControlSlot
          (case controlParent ne stamp available of
             Nothing => S (length ordered)
             Just parent => S (supportPosition ne parent ordered))
          (generatedOrchestrationAction name key world error value kind (generationName stamp))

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
