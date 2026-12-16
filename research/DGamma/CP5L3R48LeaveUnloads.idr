module DGamma.CP5L3R48LeaveUnloads

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedForeignLifecycleLeave
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked Leave's real destination; no phase test is assumed.
public export
0 l3r48LeaveUnloads :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{nameEq} @{keyEq} (LLeave actor) before = Just (tag, afterState) ->
  unloadingEndpoint @{nameEq} actor afterState = True
l3r48LeaveUnloads nameEq keyEq actor (MkSystemState ambient source) afterState tag checked =
  case foreignLeavePlanView nameEq keyEq actor ambient source tag afterState
    (checkedActionProjects nameEq keyEq (LLeave actor) (MkSystemState ambient source) afterState tag checked) of
    MkLocatedForeignLeavePlanView owner found observed =>
      case foreignLeaveReplayData observed of
        MkForeignLeaveReplayData component parent bit table undo view ownerShape _ _ afterShape =>
          trans (sym (cong (unloadingEndpoint @{nameEq} actor) afterShape))
            (rewrite lookupReplacedFiber @{nameEq} actor owner
              (MkFiber component parent bit table (Unloading undo view Nothing)) source found in Refl)
