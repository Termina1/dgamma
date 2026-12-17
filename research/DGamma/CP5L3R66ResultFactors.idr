module DGamma.CP5L3R66ResultFactors

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Two actual schedules on the originals, not erased proofs of existence.
||| The portable demand is evidence only and does not choose either schedule.
public export
record L3R66ResultFactors
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {0 initial, endL, endR : SystemState name key value world error}
  {0 tapeL : Transitions initial endL} {0 tapeR : Transitions initial endR}
  (0 protocol : RegistrationProtocol key value world error)
  (0 inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) where
  constructor MkL3R66ResultFactors
  leftSchedule : CanonicalSchedule name key world error value protocol nameEq keyEq tapeL
  rightSchedule : CanonicalSchedule name key world error value protocol nameEq keyEq tapeR
  0 portableDemand : L3R43PortableStaticDemand inputs
