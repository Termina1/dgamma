module DGamma.CP5L3R67ResultFactors

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ProposedInput
import DGamma.CP5L3R67ClosingDemand
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The two original schedules are data. Only the exact closing-parent
||| residual at this R37 input is erased.
public export
record L3R67ResultFactors
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {0 initial, endL, endR : SystemState name key value world error}
  {0 tapeL : Transitions initial endL} {0 tapeR : Transitions initial endR}
  (0 protocol : RegistrationProtocol key value world error)
  (0 inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR)
  (0 proposed : L3R37ProposedInput inputs) where
  constructor MkL3R67ResultFactors
  selectedScheduleL : CanonicalSchedule name key world error value protocol nameEq keyEq tapeL
  selectedScheduleR : CanonicalSchedule name key world error value protocol nameEq keyEq tapeR
  0 closingResidual : L3R67ClosingDemand inputs proposed
