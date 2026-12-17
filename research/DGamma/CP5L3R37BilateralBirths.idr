module DGamma.CP5L3R37BilateralBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the supplied CP3 input's live indices and raw forward/backward maps.
||| No equality of endpoint rows, ancestor tags, or final controls is stored.
public export
record L3R37BilateralBirths
  {name, key, world, error : Type} {value : key -> Type}
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {left : Transitions leftFirst leftFinal} {right : Transitions rightFirst rightFinal}
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) where
  constructor MkL3R37BilateralBirths
  0 birthsToRight : L3R37ExactBirthDemand nameEq keyEq left right
    (leftFinalGenerations (generatedRegistrationTree inputs))
    (rightFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs))
    (renameForward (currentNameBijection (endpointRenaming inputs)))
  0 birthsToLeft : L3R37ExactBirthDemand nameEq keyEq right left
    (rightFinalGenerations (generatedRegistrationTree inputs))
    (leftFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs))
    (renameBackward (currentNameBijection (endpointRenaming inputs)))
