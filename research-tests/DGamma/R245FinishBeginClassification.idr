module DGamma.R245FinishBeginClassification

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R244TerminalResolutionObstruction
import DGamma.R245BeginAfterForeignView
import DGamma.R245FinishResolutionObstruction
import Decidable.Equality

%default total
%unbound_implicits off

||| For a checked Finish followed by a foreign Begin, the observed later
||| view exactly classifies whether Begin was possible before Finish.
public export
0 r245FinishBeginClassification :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor : name) ->
  (before, cut, opened : SystemState name key value world error) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance owner) before = Just (LFinishTag, cut)) ->
  Not (actor = owner) ->
  (opening : O20BeginObservation name key world error value nameEq keyEq actor cut opened) ->
  registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} before = True ->
  Either (viewContains @{nameEq} owner (beginObservedView opening) = False,
    CheckedEarlyApplication name key world error value nameEq keyEq before (LBegin actor) LBeginTag)
    (viewContains @{nameEq} owner (beginObservedView opening) = True,
      Not (CheckedEarlyApplication name key world error value nameEq keyEq before (LBegin actor) LBeginTag))
r245FinishBeginClassification {name} {key} {world} {error} {value}
  nameEq keyEq owner actor before cut opened checked distinct opening valid =
  classify (viewContains @{nameEq} owner (beginObservedView opening)) Refl
  where
    0 classify : (observed : Bool) -> viewContains @{nameEq} owner (beginObservedView opening) = observed ->
      Either (viewContains @{nameEq} owner (beginObservedView opening) = False,
        CheckedEarlyApplication name key world error value nameEq keyEq before (LBegin actor) LBeginTag)
        (viewContains @{nameEq} owner (beginObservedView opening) = True,
          Not (CheckedEarlyApplication name key world error value nameEq keyEq before (LBegin actor) LBeginTag))
    classify False excludes = Left (excludes,
      r245BeginAfterForeignView nameEq keyEq actor before cut opened (LAdvance owner) LFinishTag checked distinct opening valid excludes)
    classify True contains = Right (contains,
      r244TerminalResolutionObstruction nameEq keyEq actor before cut opened (LAdvance owner) LFinishTag checked distinct opening
        (r245FinishResolutionObstruction nameEq keyEq owner before cut checked valid
          (dependencies (componentDependencies (beginObservedComponent opening))) (beginObservedView opening)
          (beginObservedResolved opening) contains))
