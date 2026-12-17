module DGamma.R247CheckedRemovePhase

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native Remove independently establishes a retired, inactive and
||| childless pre-state, and the exact deletion successor. The observed
||| row may be supplied by a scanner, but its phase may not.
public export
0 r247CheckedRemovePhase :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (child : name) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (row : Fiber name key value world error) -> lookupFiber @{nameEq} child (registry before) = Just row ->
  checkedApplyAction @{nameEq} @{keyEq} (ORemove child) before = Just (tag, afterState) ->
  (tag = ORemoveTag, retired row = True, isInactive (fiberLifecycle row) = True,
   hasChild @{nameEq} {name} {key} {value} {world} {error} child (registry before) = False,
   afterState = MkSystemState {name} {key} {value} {world} {error} (worldState before) (deleteBinding @{nameEq} child (registry before)))
r247CheckedRemovePhase nameEq keyEq child (MkSystemState ambient source) afterState tag row found checked =
  case removeSuccessView nameEq keyEq child ambient source tag afterState
      (checkedActionProjects nameEq keyEq (ORemove child) (MkSystemState ambient source) afterState tag checked) of
    MkRemoveSuccessView observed authentic guards noChildren => case justInjective (trans (sym found) authentic) of
      Refl => (Refl, boolAndLeft _ _ guards, boolAndLeft _ _ (boolAndRight _ _ guards), noChildren, Refl)
