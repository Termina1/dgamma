module DGamma.CP5L3R43PortableStaticCriterion

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43ParentAtBirth
import DGamma.CP5L3R43RetireAtStamp
import Decidable.Equality

%default total
%unbound_implicits off

||| Original-data restatement for one fixed pair of generated query keys.
||| The uniform parent equation reads both actual pre-birth prefixes, not
||| either endpoint. Both births insert one literal component.
public export
record L3R43PortableStaticCriterion
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {0 firstL, endL, firstR, endR : SystemState name key value world error}
  {0 tapeL : Transitions firstL endL} {0 tapeR : Transitions firstR endR}
  (0 inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR)
  (0 actorL, actorR : name) where
  constructor MkL3R43PortableStaticCriterion
  0 literalBirthComponent : Component key value world error
  0 birthParentL : name
  0 birthParentR : name
  0 nativeBirthL : LocatedGeneratedRegistration actorL birthParentL literalBirthComponent tapeL
  0 nativeBirthR : LocatedGeneratedRegistration actorR birthParentR literalBirthComponent tapeR
  0 nativeCurrentL : lookupCurrentGeneration @{nameEq} actorL (leftFinalGenerations (generatedRegistrationTree inputs)) =
    Just (registrationGeneration nativeBirthL)
  0 nativeCurrentR : lookupCurrentGeneration @{nameEq} actorR (rightFinalGenerations (generatedRegistrationTree inputs)) =
    Just (registrationGeneration nativeBirthR)
  0 nativeChildImage : generationForward (generatedGenerationBijection inputs) (registrationGeneration nativeBirthL) =
    registrationGeneration nativeBirthR
  0 parentReadL : L3R43ParentAtBirth nameEq nativeBirthL
  0 parentReadR : L3R43ParentAtBirth nameEq nativeBirthR
  0 nativeParentImage : generationForward (generatedGenerationBijection inputs) (parentBirthStamp parentReadL) =
    parentBirthStamp parentReadR
  0 nativeRetireForward : L3R43RetireAtStamp nameEq tapeL (registrationGeneration nativeBirthL) ->
    L3R43RetireAtStamp nameEq tapeR (registrationGeneration nativeBirthR)
  0 nativeRetireBackward : L3R43RetireAtStamp nameEq tapeR (registrationGeneration nativeBirthR) ->
    L3R43RetireAtStamp nameEq tapeL (registrationGeneration nativeBirthL)
