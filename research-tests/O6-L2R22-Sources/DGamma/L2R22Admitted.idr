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
