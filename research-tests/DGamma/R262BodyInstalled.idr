module DGamma.R262BodyInstalled

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R262ActivationBody
import Decidable.Equality

%default total
%unbound_implicits off

||| Derive installation at each boundary, including the Finish endpoint,
||| from the actual checked LAdvance equations. Unlike a Maybe inspector
||| this restricted producer cannot fail, and says nothing about the exterior.
public export
0 r262BodyInstalled : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, last : SystemState name key value world error} -> {body : Transitions first last} ->
  R262ActivationBody nameEq keyEq owner body -> InstalledTrace name key world error value nameEq keyEq owner body
r262BodyInstalled {name} {key} {world} {error} {value} nameEq keyEq owner = go
  where
    0 atAdvance : (before, after : SystemState name key value world error) -> (tag : RuleTag) ->
      (checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance owner) before = Just (tag, after)) ->
      (installedAt @{nameEq} owner before = True, installedAt @{nameEq} owner after = True)
    atAdvance before after tag checked =
      case installationEvolutionStep nameEq keyEq owner (LAdvance owner) tag before after checked of
        RemainedInstalled present survives => (present, survives)
        RemainedUninstalled absent _ => void (uninhabited (trans (sym absent)
          (lAdvanceStartsInstalled nameEq keyEq owner before after tag
            (checkedActionProjects nameEq keyEq (LAdvance owner) before after tag checked))))

    0 go : {from, end : SystemState name key value world error} -> {trace : Transitions from end} ->
      R262ActivationBody nameEq keyEq owner trace -> InstalledTrace name key world error value nameEq keyEq owner trace
    go (R262CheckedFinish {first} {last} checked) = case atAdvance first last LFinishTag checked of
      (present, survives) => InstalledStep (LAdvance owner) LFinishTag checked NoTransitions present (InstalledEnd survives)
    go (R262CheckedIter {first} {middle} checked rest later) = case atAdvance first middle LIterTag checked of
      (present, _) => InstalledStep (LAdvance owner) LIterTag checked rest present (go later)
