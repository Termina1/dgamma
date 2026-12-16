module DGamma.CP5L3R19CP3Premises

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The CP3 confluence premises at the real crossed host, apart from the
||| separately indexed same-inputs witness. In particular A9, uniqueness,
||| and canonical schedules are not input fields of this record.
public export
record L3R19CP3Premises
  (nameEq : DecEq Nat) (keyEq : DecEq Void)
  (protocol : RegistrationProtocol Void (const Unit) Unit Void)
  {initial, endL, endR : SystemState Nat Void (const Unit) Unit Void}
  (left : Transitions initial endL) (right : Transitions initial endR) where
  constructor MkL3R19CP3Premises
  0 alignedLeft : AlignedTransitions Nat Void Unit Void (const Unit) nameEq keyEq left
  0 alignedRight : AlignedTransitions Nat Void Unit Void (const Unit) nameEq keyEq right
  0 disciplinedLeft : RegistrationDiscipline protocol nameEq left
  0 disciplinedRight : RegistrationDiscipline protocol nameEq right
  0 initialWellFormed : registryWellFormed @{nameEq} @{keyEq} initial = True
  0 initialEmpty : bindings (registry initial) = []
  0 quietLeft : quiet @{nameEq} @{keyEq} endL = True
  0 quietRight : quiet @{nameEq} @{keyEq} endR = True
  0 healthyLeft : noFailedFibers endL = True
  0 healthyRight : noFailedFibers endR = True
  0 totalLeft : TraceComponentsTotal nameEq keyEq left
  0 totalRight : TraceComponentsTotal nameEq keyEq right
  0 independentLeft : TraceIndependent Nat Void Unit Void (const Unit) keyEq left
  0 independentRight : TraceIndependent Nat Void Unit Void (const Unit) keyEq right
