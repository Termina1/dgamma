module DGamma.L2R71FinishAcrossNativeInsert

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R71InactiveInsertFrame
import DGamma.L2R71PairedFinishShape

%default total
%unbound_implicits off

||| Native Finish across an actual adjacent foreign root insertion. Invert
||| the insertion to preserve the exact committed capability, not just its
||| list of dependency names. The payload follows the old successful callback.
export
0 finishAcrossNativeInsert : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor, root : name) -> (0 foreign : Not (actor = root)) ->
  (component : Component key value world error) -> (a, b : SystemState name key value world error) ->
  (row : Fiber name key value world error) -> (0 oldFound : lookupFiber @{ne} actor (registry a) = Just row) ->
  (0 entered : checkedApplyAction @{ne} @{ke} (OInsert root Root component) a = Just (OInsertTag, b)) ->
  (oldEnd, newEnd : SystemState name key value world error) ->
  (0 oldChecked : checkedApplyAction @{ne} @{ke} (LAdvance actor) a = Just (LFinishTag, oldEnd)) ->
  (0 newChecked : checkedApplyAction @{ne} @{ke} (LAdvance actor) b = Just (LFinishTag, newEnd)) ->
  (afterWorld : world ** finished : Fiber name key value world error **
    (NativeActionShape name key world error value ne ke (LAdvance actor) a LFinishTag
       (MkRuntimeSnapshot afterWorld (replaceEntries @{ne} actor finished (bindings (registry a)))),
     NativeActionShape name key world error value ne ke (LAdvance actor) b LFinishTag
       (MkRuntimeSnapshot afterWorld (replaceEntries @{ne} actor finished (bindings (registry b))))))
finishAcrossNativeInsert {name} {key} {world} {error} {value} ne ke actor root foreign component
    (MkSystemState ambient cells) b row oldFound entered oldEnd newEnd oldChecked newChecked =
  case foreignInsertPlanView ne ke root Root component ambient cells OInsertTag b
    (checkedActionProjects ne ke (OInsert root Root component) (MkSystemState ambient cells) b OInsertTag entered) of
    MkForeignInsertPlanView absent _ =>
      case inactiveInsertFrame ne ke actor root foreign Root component (MkSystemState ambient cells) b row entered of
        (_, lookupFrame, targetFrame) =>
          pairedFinishShape ne ke actor ambient cells (insertBinding @{ne} root (freshFiber component Root) cells absent)
            row oldFound (trans lookupFrame oldFound) targetFrame
            (\view => resolveCommittedValuesInactiveInsert {name} {key} {world} {error} {value} ne ke
              (dependencies (componentDependencies (fiberComponent row))) view root component Root cells absent)
            oldEnd newEnd oldChecked newChecked
