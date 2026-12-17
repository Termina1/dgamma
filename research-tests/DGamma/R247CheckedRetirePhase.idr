module DGamma.R247CheckedRetirePhase

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native Retire only flips the retirement bit of this row. It does not
||| imply it was previously false or the actor was inactive.
public export
0 r247CheckedRetirePhase :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (child : name) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (row : Fiber name key value world error) -> lookupFiber @{nameEq} child (registry before) = Just row ->
  checkedApplyAction @{nameEq} @{keyEq} (ORetire child) before = Just (tag, afterState) ->
  (tag = ORetireTag,
   afterState = MkSystemState (worldState before) (replaceBinding @{nameEq} child (retireFiber row) (registry before)))
r247CheckedRetirePhase nameEq keyEq child (MkSystemState ambient source) afterState tag row found checked =
  case retireSuccessView nameEq keyEq child ambient source tag afterState
      (checkedActionProjects nameEq keyEq (ORetire child) (MkSystemState ambient source) afterState tag checked) of
    MkRetireSuccessView observed authentic => case justInjective (trans (sym found) authentic) of
      Refl => (Refl, Refl)
