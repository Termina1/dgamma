module DGamma.CP5L3R60LandingCapture

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48StageYield
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native success of a nonempty LAdvance which installs its image but
||| lands in Unloading. The rule tag alone says none of these things:
||| neither an explicit LDivert nor empty LAdvance contributes a callback.
public export
record L3R60LandingCapture
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
  (before, afterState : SystemState name key value world error)
  (component : Component key value world error) (parent : Parent name) (bit : Bool)
  (table : OwnedTable key value (componentProvisions component))
  (priorUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))
  (view : View name (dependencies (componentDependencies component)))
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) where
  constructor MkL3R60LandingCapture
  0 landingChecked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (LDivertTag, afterState)
  0 landingSource : lookupFiber @{nameEq} actor (registry before) =
    Just (MkFiber component parent bit table (Reloading (step :: rest) priorUndo view))
  landingYield : L3R48StageYield nameEq keyEq before component table view step
  0 landingMiss : targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
    (MkFiber component parent bit table (Reloading (step :: rest) priorUndo view)) (registry before)) view = False
  0 landingDestination : lookupFiber @{nameEq} actor (registry afterState) =
    Just (MkFiber component parent bit (localTable (stageAfter landingYield))
      (Unloading (pushLocalUndo @{keyEq} (componentProvisions component) priorUndo (stageInverse landingYield)) view Nothing))
  0 landingAmbient : worldState afterState = localWorld (stageAfter landingYield)
