module DGamma.R245BeginAfterForeignView

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R244TerminalResolvedGuard
import DGamma.R245ResolveForeignViewBefore
import Decidable.Equality

%default total
%unbound_implicits off

||| The observed later Begin licenses an earlier Begin when its actual view
||| excludes the foreign updater. The earlier destination is produced here,
||| not given to the proof; owner WF is the production admission guard.
public export
0 r245BeginAfterForeignView :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, cut, opened : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, cut)) ->
  Not (actor = actionOwner action) ->
  (opening : O20BeginObservation name key world error value nameEq keyEq actor cut opened) ->
  registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} before = True ->
  viewContains @{nameEq} (actionOwner action) (beginObservedView opening) = False ->
  CheckedEarlyApplication name key world error value nameEq keyEq before (LBegin actor) LBeginTag
r245BeginAfterForeignView nameEq keyEq actor before cut opened action tag checked distinct opening valid excludes =
  case r245ResolveForeignViewBefore nameEq keyEq (dependencies (componentDependencies (beginObservedComponent opening)))
    before cut (actionOwner action)
    (applyActionLocalUpdate nameEq keyEq action before cut tag (checkedActionProjects nameEq keyEq action before cut tag checked))
    (beginObservedView opening) (beginObservedResolved opening) excludes of
    (view ** earlier) => r244TerminalResolvedGuard nameEq keyEq actor before cut opened action tag checked distinct opening valid view earlier
