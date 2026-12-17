module DGamma.R244BeginBeforeTerminal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5O20RightOpeningTransportSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Derive the early destination from the real following Begin. A checked
||| foreign edge preserves the opening actor's lookup. The remaining
||| sufficient condition is resolver preservation for its observed fiber.
public export
0 r244BeginBeforeTerminal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, cut, opened : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, cut)) ->
  Not (actor = actionOwner action) ->
  (opening : O20BeginObservation name key world error value nameEq keyEq actor cut opened) ->
  registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} before = True ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (dependencies (componentDependencies (beginObservedComponent opening))) (registry before) =
   resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (dependencies (componentDependencies (beginObservedComponent opening))) (registry cut)) ->
  CheckedEarlyApplication name key world error value nameEq keyEq before (LBegin actor) LBeginTag
r244BeginBeforeTerminal nameEq keyEq actor before cut opened action tag checked distinct opening valid resolves =
  o20RightBeginAtEarlierObservation nameEq keyEq actor before cut opened opening valid
    (sym (systemLocalUpdateForeign nameEq actor (actionOwner action) distinct before cut
      (applyActionLocalUpdate nameEq keyEq action before cut tag
        (checkedActionProjects nameEq keyEq action before cut tag checked)))) resolves
