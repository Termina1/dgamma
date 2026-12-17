module DGamma.CP5L3R41GeneratedStaticCriterion

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R39ClosingParentCase
import DGamma.CP5L3R40RetireAtStamp
import Decidable.Equality

%default total
%unbound_implicits off

||| Separate research criterion for one pair of queried generated keys.
||| Use it at the fixed raw image or preimage. Its data are original
||| birth coordinates and same-generation suffix controls, not endpoints.
||| The extra historical-parent equation is demanded only on a certified
||| both-closing arm; the retained arm needs no new premise.
public export
record L3R41GeneratedStaticCriterion
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {0 firstL, endL, firstR, endR : SystemState name key value world error}
  {0 tapeL : Transitions firstL endL} {0 tapeR : Transitions firstR endR}
  (0 inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR)
  (0 actorL, actorR : name) where
  constructor MkL3R41GeneratedStaticCriterion
  0 initialBirthComponent : Component key value world error
  0 initialParentL : name
  0 initialParentR : name
  0 originalBirthL : LocatedGeneratedRegistration actorL initialParentL initialBirthComponent tapeL
  0 originalBirthR : LocatedGeneratedRegistration actorR initialParentR initialBirthComponent tapeR
  0 currentBirthL : lookupCurrentGeneration @{nameEq} actorL (leftFinalGenerations (generatedRegistrationTree inputs)) =
    Just (registrationGeneration originalBirthL)
  0 currentBirthR : lookupCurrentGeneration @{nameEq} actorR (rightFinalGenerations (generatedRegistrationTree inputs)) =
    Just (registrationGeneration originalBirthR)
  0 mappedChildBirth : generationForward (generatedGenerationBijection inputs) (registrationGeneration originalBirthL) =
    registrationGeneration originalBirthR
  0 closingParentStamps :
    (closing : L3R39ClosingParentCase nameEq (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs))
      tapeL tapeR actorL initialParentL actorR initialParentR initialBirthComponent initialBirthComponent
      (registrationOrdinal originalBirthL) (registrationOrdinal originalBirthR)) ->
    generationForward (generatedGenerationBijection inputs)
      (activationParentGeneration (deletedActivation (closureAtBirth (closingL closing)))) =
    activationParentGeneration (deletedActivation (closureAtBirth (closingR closing)))
  0 retireToRight : L3R40RetireAtStamp nameEq tapeL (registrationGeneration originalBirthL) ->
    L3R40RetireAtStamp nameEq tapeR (generationForward (generatedGenerationBijection inputs) (registrationGeneration originalBirthL))
  0 retireToLeft : L3R40RetireAtStamp nameEq tapeR (generationForward (generatedGenerationBijection inputs) (registrationGeneration originalBirthL)) ->
    L3R40RetireAtStamp nameEq tapeL (registrationGeneration originalBirthL)
