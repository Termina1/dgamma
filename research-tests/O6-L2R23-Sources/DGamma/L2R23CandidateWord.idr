module DGamma.L2R23CandidateWord

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R2SmallStates
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6FrontNormal
import DGamma.L2R6Iteration
import DGamma.L2R6IterationObligations
import DGamma.L2R6Phase
import DGamma.L2R10OrdinalData
import DGamma.L2R10UniqueMoveDomain
import DGamma.L2R11WordInventory
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R19PhaseStructure
import DGamma.L2R19Root5Passage
import DGamma.L2R20Frontier
import DGamma.L2R22SelectedObservations
import DGamma.L2R23SelectedPhase
import Data.Bool
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Native Retire transforms the actual observed fiber to its retired form
||| under ANY lawful observation dictionary. The native source may differ
||| in all unrelated cells; the checked guard and the observation are not
||| equated, and deterministic dictionary function equality is not used.
export
0 selectedRetireLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (reader : DecEq name) -> (selected : name) -> (f : Fiber name key value world error) ->
  (edge : Transition before afterState) -> (0 action : transitionAction edge = ORetire selected) ->
  (0 beforeFound : lookupFiber {name} {key} {world} {error} {value} @{reader} selected (registry before) = Just f) ->
  lookupFiber {name} {key} {world} {error} {value} @{reader} selected (registry afterState) = Just (retireFiber f)
selectedRetireLookup {name} {key} {world} {error} {value} {before = MkSystemState ambient (MkCoeffectContext entries unique)} {afterState}
  reader selected f (Fired ne ke a tag checked) action beforeFound = case action of
    Refl => case retireSuccessView ne ke selected ambient (MkCoeffectContext entries unique) tag afterState
      (checkedActionProjects ne ke (ORetire selected) (MkSystemState ambient (MkCoeffectContext entries unique)) afterState tag checked) of
      MkRetireSuccessView old found =>
        trans (lookupFiberDecEqCoherent reader ne selected (replaceBinding @{ne} selected (retireFiber old) (MkCoeffectContext entries unique)))
          (trans (lookupReplaceEntries @{ne} selected old (retireFiber old) entries found)
            (cong (Just . retireFiber) (justInjective (trans (sym found)
              (trans (lookupFiberDecEqCoherent ne reader selected (MkCoeffectContext entries unique)) beforeFound)))))

||| Match a complete word against the actual native trace one edge at a
||| time. Each label is read from its native edge without transporting
||| registry equality or comparing the contained proof and dictionaries.
public export
data NativeLabelSpine : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  Transitions first last -> List (Action name key value world error) -> Type where
  ReadNothing : {name, key, world, error : Type} -> {value : key -> Type} ->
    (at : SystemState name key value world error) -> NativeLabelSpine (NoTransitions {state = at}) []
  ReadOne : {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, mid, last : SystemState name key value world error} ->
    {tail : Transitions mid last} -> {steps : List (Action name key value world error)} ->
    (event : Action name key value world error) -> (edge : Transition first mid) ->
    (0 exact : transitionAction edge = event) ->
    NativeLabelSpine tail steps -> NativeLabelSpine (MoreTransitions edge tail) (event :: steps)

||| Turn the old move's honest native word equation into actual observed
||| edges, with no hypothesis of the same original native prefix.
export
0 readNativeWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (labels : List (Action name key value world error)) -> (0 exact : nativeActionWord trail = labels) ->
  NativeLabelSpine trace labels
readNativeWord (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) [] exact = ReadNothing state
readNativeWord (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) (_ :: _) exact = absurd exact
readNativeWord (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke a tag checked) rest tail) [] exact = absurd exact
readNativeWord (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke a tag checked) rest tail) (b :: labels) exact =
  ReadOne b (Fired ne ke a tag checked) (fst (consInjective exact)) (readNativeWord tail labels (snd (consInjective exact)))

||| Preserve an observed child lookup at a foreign native action selected
||| by label, even at independently checked states and dictionaries.
export
0 followForeignLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (reader : DecEq name) -> (selected : name) -> (f : Fiber name key value world error) ->
  (edge : Transition before afterState) -> (label : Action name key value world error) ->
  (0 actual : transitionAction edge = label) -> (0 foreign : Not (selected = actionOwner label)) ->
  (0 observed : lookupFiber {name} {key} {world} {error} {value} @{reader} selected (registry before) = Just f) ->
  lookupFiber {name} {key} {world} {error} {value} @{reader} selected (registry afterState) = Just f
followForeignLabel reader selected f edge label actual foreign observed =
  trans (foreignLookupSeenAcrossNative reader selected edge (\same => foreign (trans same (cong actionOwner actual)))) observed

||| Consume the actual release Boolean before inspecting the rest of the
||| checked window. The other native edge and its guards stay opaque.
export
0 releaseWindowConsObserved : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, mid, last : SystemState name key value world error} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) -> (at, budget : Nat) ->
  (edge : Transition first mid) -> {tail : Transitions mid last} -> {placed : List Nat} ->
  (seen : Bool) -> (0 guard : ownChildReleaseStep ne ke comp first (transitionAction edge) = seen) ->
  (0 rest : nativeReleaseWindow ne ke comp (S at) budget tail = placed) ->
  nativeReleaseWindow ne ke comp at (S budget) (MoreTransitions edge tail) = (if seen then at :: placed else placed)
releaseWindowConsObserved ne ke comp at budget edge False guard rest = rewrite guard in rest
releaseWindowConsObserved ne ke comp at budget edge True guard rest = rewrite guard in cong (at ::) rest

||| Align at a physical word split without equality of native prefixes.
||| Both a selected pair and its entire suffix are recovered from the old
||| word and a length, using constructor injectivity of labels only.
export
0 fixedPairWordSplit : {a : Type} ->
  (left, known : List a) -> (first, next, expectedFirst, expectedNext : a) -> (rest, expectedRest : List a) ->
  (0 sameLength : length left = length known) ->
  (0 whole : left ++ first :: next :: rest = known ++ expectedFirst :: expectedNext :: expectedRest) ->
  (left = known, first = expectedFirst, next = expectedNext, rest = expectedRest)
fixedPairWordSplit [] [] first next expectedFirst expectedNext rest expectedRest sameLength whole =
  case consInjective whole of
    (sameFirst, tails) => case consInjective tails of (sameNext, suffix) => (Refl, sameFirst, sameNext, suffix)
fixedPairWordSplit [] (y :: ys) first next expectedFirst expectedNext rest expectedRest sameLength whole = absurd sameLength
fixedPairWordSplit (x :: xs) [] first next expectedFirst expectedNext rest expectedRest sameLength whole = absurd sameLength
fixedPairWordSplit (x :: xs) (y :: ys) first next expectedFirst expectedNext rest expectedRest sameLength whole =
  case consInjective whole of
    (front, remaining) => case fixedPairWordSplit xs ys first next expectedFirst expectedNext rest expectedRest
      (cong pred sameLength) remaining of
      (prefixSame, sameFirst, sameNext, suffix) => (cong2 (::) front prefixSame, sameFirst, sameNext, suffix)

||| The words and the physical pair position, NOT a shared native prefix,
||| characterize the label swap of an old AdmittedDistanceMove against a
||| known literal source decomposition. No dictionary or registry equality.
export
0 oldMoveWordReframed : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldLast, newLast : SystemState name key value world error} ->
  {old : Transitions initial oldLast} -> {new : Transitions initial newLast} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old} ->
  {newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new} ->
  (step : AdmittedDistanceMove name key world error value ne ke oldTrail newTrail) ->
  (beforeWord, afterWord : List (Action name key value world error)) -> (first, next : Action name key value world error) ->
  (0 lengthBefore : length (prefixWord step) = length beforeWord) ->
  (0 original : nativeActionWord oldTrail = beforeWord ++ first :: next :: afterWord) ->
  nativeActionWord newTrail = beforeWord ++ next :: first :: afterWord
oldMoveWordReframed step beforeWord afterWord first next lengthBefore original =
  case (fixedPairWordSplit (prefixWord step) beforeWord (crossedAction step)
    (OInsert (movedRoot step) Root (movedComponent step)) first next (suffixWord step) afterWord lengthBefore
    (trans (sym (oldWordExact step)) original)) of
    (sameFront, swappedFirst, swappedNext, sameEnd) => trans (newWordExact step)
      (cong2 (++) sameFront (cong2 (::) swappedNext (cong2 (::) swappedFirst sameEnd)))
