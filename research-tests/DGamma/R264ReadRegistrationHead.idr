module DGamma.R264ReadRegistrationHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.R247LocatedCheckedEquation
import DGamma.R264LocatedHead
import DGamma.R264RegistrationRow
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked insertion and exact fresh row from native alignment.
||| A ChildOf annotation comes from the grammar at this edge, not its name.
public export
0 r264ReadRegistrationHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (registered : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  {before, next, final : SystemState name key value world error} ->
  (edge : Transition before next) -> (rest : Transitions next final) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge rest) ->
  transitionAction edge = OInsert registered parent component ->
  R264RegistrationRow nameEq keyEq registered parent component edge
r264ReadRegistrationHead {name} {key} {world} {error} {value}
    nameEq keyEq registered parent component {before} {next} edge rest aligned request =
  readChecked (r247LocatedCheckedEquation nameEq keyEq aligned (r264LocatedHead edge rest request))
  where
    0 readTagAndAbsence : (at : SystemState name key value world error) -> (tag : RuleTag) ->
      applyAction @{nameEq} @{keyEq} (OInsert registered parent component) at = Just (tag, next) ->
      (tag = OInsertTag, lookupFiber @{nameEq} {name} {key} {value} {world} {error}
        registered (registry at) = Nothing)
    readTagAndAbsence (MkSystemState ambient source) tag raw =
      case foreignInsertPlanView nameEq keyEq registered parent component ambient source tag next raw of
        MkForeignInsertPlanView absent _ => (Refl, absent)

    0 readChecked : checkedApplyAction @{nameEq} @{keyEq} (OInsert registered parent component) before =
      Just (transitionTag edge, next) -> R264RegistrationRow nameEq keyEq registered parent component edge
    readChecked checked = readRaw
      (checkedActionProjects nameEq keyEq (OInsert registered parent component) before next (transitionTag edge) checked)
      where
        0 readRaw : applyAction @{nameEq} @{keyEq} (OInsert registered parent component) before =
          Just (transitionTag edge, next) -> R264RegistrationRow nameEq keyEq registered parent component edge
        readRaw raw = case readTagAndAbsence before (transitionTag edge) raw of
          (tag, absent) => MkR264RegistrationRow request tag checked absent
            (oInsertResultLookup nameEq keyEq registered parent component before next (transitionTag edge) raw)
