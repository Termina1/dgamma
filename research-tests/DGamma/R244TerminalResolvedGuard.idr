module DGamma.R244TerminalResolvedGuard

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ResolvedOpeningRowSpike
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| For admission alone the earlier resolver need only succeed; it need
||| not select the later view. The foreign edge supplies the clean owner's
||| physical lookup, and the proof builds its actual checked destination.
public export
0 r244TerminalResolvedGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, cut, opened : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, cut)) ->
  Not (actor = actionOwner action) ->
  (opening : O20BeginObservation name key world error value nameEq keyEq actor cut opened) ->
  registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} before = True ->
  (view : View name (dependencies (componentDependencies (beginObservedComponent opening)))) ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (dependencies (componentDependencies (beginObservedComponent opening))) (registry before) = Just view) ->
  CheckedEarlyApplication name key world error value nameEq keyEq before (LBegin actor) LBeginTag
r244TerminalResolvedGuard nameEq keyEq actor before cut opened action tag checked distinct
    (MkO20BeginObservation component parent table _ found _ _) valid view resolves =
  o19BeginAtResolvedState nameEq keyEq actor before component parent table view
    (trans (sym (systemLocalUpdateForeign nameEq actor (actionOwner action) distinct before cut
      (applyActionLocalUpdate nameEq keyEq action before cut tag
        (checkedActionProjects nameEq keyEq action before cut tag checked)))) found)
    resolves valid
