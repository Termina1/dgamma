module DGamma.L2R24AdmittedCuts

import Builtin
import Prelude.Basics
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
import DGamma.L2R19IndexedCore
import DGamma.L2R20Frontier
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireSquare
import DGamma.L2R22Admitted
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Project the exact full words of one genuinely checked native motion,
||| without observing proof/dictionary identity in its tails.
export
0 literalPassageWords : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldLast, newLast : SystemState name key value world error} ->
  {old : Transitions initial oldLast} -> {new : Transitions initial newLast} ->
  (oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (motion : NativeRootPassage name key world error value old new) ->
  (nativeActionWord oldTrail = replayActionWord (passagePrefix motion) ++ passageCrossed motion ::
      OInsert (passageRoot motion) Root (passageComponent motion) :: replayActionWord (passageOldTail motion),
   nativeActionWord newTrail = replayActionWord (passagePrefix motion) ++ OInsert (passageRoot motion) Root (passageComponent motion) ::
      passageCrossed motion :: replayActionWord (passageOldTail motion))
literalPassageWords oldTrail newTrail motion =
  (trans (wordFromNativeSplit oldTrail (passagePrefix motion) (passageOldCross motion) (passageOldRoot motion)
      (passageOldTail motion) (passageOldSplit motion)) (cong (replayActionWord (passagePrefix motion) ++)
      (cong2 (::) (passageOldCrossAction motion) (cong2 (::) (passageOldRootAction motion) Refl))),
   trans (wordFromNativeSplit newTrail (passagePrefix motion) (passageNewRoot motion) (passageNewCross motion)
      (passageNewTail motion) (passageNewSplit motion)) (cong (replayActionWord (passagePrefix motion) ++)
      (cong2 (::) (passageNewRootAction motion) (cong2 (::) (passageNewCrossAction motion)
        (trans (sym (trailObservesIndexedWord (passageNewTailTrail motion)))
          (trans (sym (passageTailWord motion)) (trailObservesIndexedWord (passageOldTailTrail motion))))))))

||| A differing Retire / root-insert at the same physical ordinal must be
||| the first changed slot of a word swap with a root as its old second
||| edge. An unchanged prefix or suffix cannot produce this pair.
export
0 selectRetireSwapAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  (pre, post : List (Action name key value world error)) ->
  (cross : Action name key value world error) -> (moving, root, child : name) ->
  (movingComp, component : Component key value world error) -> (slot : Nat) ->
  (0 before : head' (drop slot (pre ++ cross :: OInsert moving Root movingComp :: post)) = Just (ORetire child)) ->
  (0 afterHere : head' (drop slot (pre ++ OInsert moving Root movingComp :: cross :: post)) = Just (OInsert root Root component)) ->
  (length pre = slot, cross = ORetire child, OInsert moving Root movingComp = OInsert root Root component)
selectRetireSwapAt [] post cross moving root child movingComp component Z before afterHere =
  (Refl, justInjective before, justInjective afterHere)
selectRetireSwapAt [] post cross moving root child movingComp component (S Z) before afterHere =
  case justInjective before of Refl impossible
selectRetireSwapAt [] post cross moving root child movingComp component (S (S later)) before afterHere =
  case justInjective (trans (sym before) afterHere) of Refl impossible
selectRetireSwapAt (_ :: rest) post cross moving root child movingComp component Z before afterHere =
  case justInjective (trans (sym before) afterHere) of Refl impossible
selectRetireSwapAt (_ :: rest) post cross moving root child movingComp component (S slot) before afterHere =
  case selectRetireSwapAt rest post cross moving root child movingComp component slot before afterHere of
    (cut, crossed, born) => (cong S cut, crossed, born)
