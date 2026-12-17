module DGamma.L2R79PairCheckedBegin

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R71InactiveInsertFrame
import DGamma.L2R71PairedBeginShape

%default total
%unbound_implicits off

||| Preserve the inactive owner and its target query across the exact
||| early Root insertion; invert both native Begin equations to obtain
||| one opened payload (including the captured target view).
export
0 pairCheckedBegin : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor, root : name) -> (0 foreign : Not (actor = root)) ->
  (comp : Component key value world error) -> (old, new : SystemState name key value world error) ->
  (row : Fiber name key value world error) -> (0 found : lookupFiber @{ne} actor (registry old) = Just row) ->
  (0 inserted : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) old = Just (OInsertTag, new)) ->
  (oldEnd, newEnd : SystemState name key value world error) ->
  (0 left : checkedApplyAction @{ne} @{ke} (LBegin actor) old = Just (LBeginTag, oldEnd)) ->
  (0 right : checkedApplyAction @{ne} @{ke} (LBegin actor) new = Just (LBeginTag, newEnd)) ->
  (ambient : world ** payload : Fiber name key value world error **
    (NativeActionShape name key world error value ne ke (LBegin actor) old LBeginTag
       (MkRuntimeSnapshot ambient (replaceEntries @{ne} actor payload (bindings (registry old)))),
     NativeActionShape name key world error value ne ke (LBegin actor) new LBeginTag
       (MkRuntimeSnapshot ambient (replaceEntries @{ne} actor payload (bindings (registry new))))))
pairCheckedBegin ne ke actor root foreign comp (MkSystemState air cells) (MkSystemState otherAir otherCells)
    row found inserted oldEnd newEnd left right =
  case inactiveInsertFrame ne ke actor root foreign Root comp (MkSystemState air cells) (MkSystemState otherAir otherCells) row inserted of
    (ambientFrame, rowFrame, targetFrame) => case ambientFrame of
      Refl => (air ** pairedBeginShape ne ke actor air air cells otherCells row found (trans rowFrame found)
        targetFrame oldEnd newEnd left right)
