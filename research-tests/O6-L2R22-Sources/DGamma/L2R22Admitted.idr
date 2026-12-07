module DGamma.L2R22Admitted

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R5CurrentCut
import DGamma.L2R5Extensional
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R11WordInventory
import DGamma.L2R18NativePassage
import Data.List
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native word observation depends on the indexed transition chain, not
||| on how its snapshots were appended or parenthesized.
export
0 trailObservesIndexedWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  nativeActionWord trail = replayActionWord trace
trailObservesIndexedWord (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) = Refl
trailObservesIndexedWord (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep state (Fired ne ke action tag checked) rest tail) =
  cong (action ::) (trailObservesIndexedWord tail)

||| Read the exact pair and tail out of a literal native split of a trail.
export
0 wordFromNativeSplit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, source, middle, localEnd, last : SystemState name key value world error} ->
  {global : Transitions initial last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value global) ->
  (pre : Transitions initial source) -> (first : Transition source middle) -> (second : Transition middle localEnd) ->
  (tail : Transitions localEnd last) ->
  (0 split : appendTransitions pre (MoreTransitions first (MoreTransitions second tail)) = global) ->
  nativeActionWord trail = replayActionWord pre ++ transitionAction first :: transitionAction second :: replayActionWord tail
wordFromNativeSplit trail pre (Fired ne ke a tagA checkedA) (Fired nextNe nextKe b tagB checkedB) tail split =
  trans (trailObservesIndexedWord trail)
    (trans (cong replayActionWord (sym split)) (wordAppend pre (MoreTransitions (Fired ne ke a tagA checkedA) (MoreTransitions (Fired nextNe nextKe b tagB checkedB) tail))))
  where
    0 wordAppend : {firstState, seam, lastState : SystemState name key value world error} ->
      (before : Transitions firstState seam) -> (after : Transitions seam lastState) ->
      replayActionWord (appendTransitions before after) = replayActionWord before ++ replayActionWord after
    wordAppend NoTransitions after = Refl
    wordAppend (MoreTransitions (Fired dname dkey action tag check) rest) after = cong (action ::) (wordAppend rest after)

||| Prefix words count all physical edges, including internal controls.
export
0 indexedWordCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) -> length (replayActionWord trace) = transitionCount trace
indexedWordCount NoTransitions = Refl
indexedWordCount (MoreTransitions (Fired ne ke action tag checked) rest) = cong S (indexedWordCount rest)

||| Upgrade a literal indexed local passage once its source crossing,
||| availability and exact scalar law have been derived. In particular this
||| is not a theorem asserting the scalar law for an arbitrary passage.
export
0 admittedFromLiteralPassage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldEnd, newEnd : SystemState name key value world error} ->
  {oldTrace : Transitions initial oldEnd} -> {newTrace : Transitions initial newEnd} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldTrace) ->
  (newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value newTrace) ->
  (passage : NativeRootPassage name key world error value oldTrace newTrace) ->
  (cross : AdmittedCrossing nameEq (passageRoot passage) (passageSource passage) (passageCrossed passage)) ->
  (0 forced : ForcedOnTrace nameEq keyEq oldTrail (S (transitionCount (passagePrefix passage)))) ->
  (0 beforeFree : DGamma.CP5AvailabilityAwarePlacement.rootDeclaredProvisionsFree name key world error value keyEq
     (passageComponent passage) (passageOldMiddle passage) = True) ->
  (0 afterFree : DGamma.CP5AvailabilityAwarePlacement.rootDeclaredProvisionsFree name key world error value keyEq
     (passageComponent passage) (passageSource passage) = True) ->
  (remaining : Nat) -> (0 beforeLaw : totalDistance nameEq keyEq oldTrail = S remaining) ->
  (0 afterLaw : totalDistance nameEq keyEq newTrail = remaining) ->
  (0 endpoint : RegistryExtensional name key world error value nameEq oldEnd newEnd) ->
  AdmittedDistanceMove name key world error value nameEq keyEq oldTrail newTrail
admittedFromLiteralPassage {name} {key} {world} {error} {value} nameEq keyEq oldTrail newTrail
  (MkNativeRootPassage root component action source oldMiddle oldLocal newMiddle newLocal
    pre oldCross oldRoot newRoot newCross oldTail newTail oldRest newRest oldCrossLabel newCrossLabel oldRootLabel newRootLabel
    oldSplit newSplit replayedWord)
  cross forced beforeFree afterFree remaining beforeLaw afterLaw endpoint =
  MkAdmittedDistanceMove root component (replayActionWord pre) action (replayActionWord oldTail)
    (MkLocatedActionOccurrence source oldMiddle pre oldCross (MoreTransitions oldRoot oldTail) oldCrossLabel oldSplit)
    (MkLocatedActionOccurrence source newMiddle pre newRoot (MoreTransitions newCross newTail) newRootLabel newSplit)
    (sym prefixCount) (sym prefixCount) cross
    (replace {p = ForcedOnTrace nameEq keyEq oldTrail} (cong S (sym prefixCount)) forced)
    (trans (wordFromNativeSplit oldTrail pre oldCross oldRoot oldTail oldSplit) (cong (replayActionWord pre ++) oldWord))
    (trans (wordFromNativeSplit newTrail pre newRoot newCross newTail newSplit) (cong (replayActionWord pre ++) newWord))
    beforeFree afterFree (S remaining) remaining beforeLaw afterLaw Refl endpoint
  where
    0 prefixCount : length (replayActionWord pre) = transitionCount pre
    prefixCount = indexedWordCount pre
    0 oldWord : transitionAction oldCross :: transitionAction oldRoot :: replayActionWord oldTail =
      action :: OInsert root Root component :: replayActionWord oldTail
    oldWord = cong2 (::) oldCrossLabel (cong2 (::) oldRootLabel Refl)
    0 newWord : transitionAction newRoot :: transitionAction newCross :: replayActionWord newTail =
      OInsert root Root component :: action :: replayActionWord oldTail
    newWord = cong2 (::) newRootLabel (cong2 (::) newCrossLabel
      (trans (sym (trailObservesIndexedWord newRest)) (trans (sym replayedWord) (trailObservesIndexedWord oldRest))))
