module DGamma.CP5L3R7RegistrationPreservesYield

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native Insert yields a genuinely new child but does not advance the
||| parent's iterator. Its complete observed Reloading cell (source step,
||| continuation, accumulator and view) is still present in the target state.
export
0 l3r7RegistrationPreservesYield :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  (child, parent : name) -> (component : Component key value world error) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (OInsert child (ChildOf parent) component) before = Just (tag, afterState)) ->
  (yielded : ParentRegistrationYield protocol nameEq parent component before) ->
  lookupFiber @{nameEq} parent (registry afterState) = Just (parentFiberAtYield yielded)
l3r7RegistrationPreservesYield {name} {key} {world} {error} {value}
  nameEq keyEq protocol child parent component (MkSystemState ambient fibers) afterState tag checked yielded =
    frame (checkedActionProjects nameEq keyEq (OInsert child (ChildOf parent) component)
      (MkSystemState ambient fibers) afterState tag checked)
  where
    0 frame :
      applyAction @{nameEq} @{keyEq} (OInsert child (ChildOf parent) component) (MkSystemState ambient fibers) = Just (tag, afterState) ->
      lookupFiber @{nameEq} parent (registry afterState) = Just (parentFiberAtYield yielded)
    frame raw = trans
      (systemLocalUpdateForeign nameEq parent child
        (\same => nothingIsNotJust (trans (sym (foreignInsertViewAbsent
          (foreignInsertPlanView nameEq keyEq child (ChildOf parent) component ambient fibers tag afterState raw)))
          (trans (cong (\owner => lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner fibers) (sym same))
            (parentFoundAtYield yielded))))
        (MkSystemState ambient fibers) afterState
        (applyActionLocalUpdate nameEq keyEq (OInsert child (ChildOf parent) component)
          (MkSystemState ambient fibers) afterState tag raw))
      (parentFoundAtYield yielded)
