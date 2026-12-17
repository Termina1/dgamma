module DGamma.CP5L3R67SelectedBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| The birth-only part of the portable row, oriented left-to-right even
||| on a right query. Its producers read the actual R37 birth selectors.
public export
record L3R67SelectedBirths
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {0 initial, endL, endR : SystemState name key value world error}
  {0 tapeL : Transitions initial endL} {0 tapeR : Transitions initial endR}
  (0 inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR)
  (0 actorL, actorR : name) where
  constructor MkL3R67SelectedBirths
  0 selectedComponent : Component key value world error
  0 selectedParentL : name
  0 selectedParentR : name
  0 selectedBirthL : LocatedGeneratedRegistration actorL selectedParentL selectedComponent tapeL
  0 selectedBirthR : LocatedGeneratedRegistration actorR selectedParentR selectedComponent tapeR
  0 selectedCurrentL : lookupCurrentGeneration @{nameEq} actorL (leftFinalGenerations (generatedRegistrationTree inputs)) =
    Just (registrationGeneration selectedBirthL)
  0 selectedCurrentR : lookupCurrentGeneration @{nameEq} actorR (rightFinalGenerations (generatedRegistrationTree inputs)) =
    Just (registrationGeneration selectedBirthR)
  0 selectedChildImage : generationForward (generatedGenerationBijection inputs) (registrationGeneration selectedBirthL) =
    registrationGeneration selectedBirthR
