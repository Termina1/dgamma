module DGamma.CP5L3R45StaticBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Intermediate readback anchored to the two actual queried cells. Both
||| births insert the literal left payload. Parent coordinates here are raw
||| final-name observations; historical parent stamps are not a field.
public export
record L3R45StaticBirths
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {0 initial, endL, endR : SystemState name key value world error}
  {0 tapeL : Transitions initial endL} {0 tapeR : Transitions initial endR}
  (0 inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR)
  (0 actorL, actorR : name) (0 cellL, cellR : Fiber name key value world error) where
  constructor MkL3R45StaticBirths
  0 observedLeft : lookupFiber @{nameEq} actorL (registry endL) = Just cellL
  0 observedRight : lookupFiber @{nameEq} actorR (registry endR) = Just cellR
  0 rawParentL : name
  0 rawParentR : name
  0 ownedLeft : fiberParent cellL = ChildOf rawParentL
  0 ownedRight : fiberParent cellR = ChildOf rawParentR
  0 parentObservation : ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent cellL) (fiberParent cellR)
  0 bitObservation : retired cellL = retired cellR
  0 staticBirthL : LocatedGeneratedRegistration actorL rawParentL (fiberComponent cellL) tapeL
  0 staticBirthR : LocatedGeneratedRegistration actorR rawParentR (fiberComponent cellL) tapeR
  0 staticCurrentL : lookupCurrentGeneration @{nameEq} actorL (leftFinalGenerations (generatedRegistrationTree inputs)) =
    Just (registrationGeneration staticBirthL)
  0 staticCurrentR : lookupCurrentGeneration @{nameEq} actorR (rightFinalGenerations (generatedRegistrationTree inputs)) =
    Just (registrationGeneration staticBirthR)
  0 staticChildImage : generationForward (generatedGenerationBijection inputs) (registrationGeneration staticBirthL) =
    registrationGeneration staticBirthR
