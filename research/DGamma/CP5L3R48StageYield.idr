module DGamma.CP5L3R48StageYield

import DGamma.Calculus
import DGamma.Coeffects
import Decidable.Equality

%default total
%unbound_implicits off

||| One actual callback yield from the literal origin registry, committed
||| view, ambient and normalized actor table. Nothing here compares origins.
public export
record L3R48StageYield
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key)
  (origin : SystemState name key value world error)
  (component : Component key value world error)
  (table : OwnedTable key value (componentProvisions component))
  (view : View name (dependencies (componentDependencies component)))
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) where
  constructor MkL3R48StageYield
  stageCapability : DepValues key value (dependencies (componentDependencies component))
  stageAfter : LocalState key value world (componentProvisions component)
  stageInverse : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)
  0 stageCapabilityRead : resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (dependencies (componentDependencies component)) view (registry origin) = Just stageCapability
  0 stageRan : runStepEffect step stageCapability
    (MkLocalState (worldState origin) (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (ownedValues table))) =
    Right (stageAfter, stageInverse)
