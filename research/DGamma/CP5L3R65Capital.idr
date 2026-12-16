module DGamma.CP5L3R65Capital

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Argument bundle for the common-order worker. The fields are exactly
||| the R64 C07 inputs before selecting an actor; none describes a new
||| run, a roster, a cross-original program equation, or a schedule.
public export
record L3R65Capital
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, endL, endR : SystemState name key value world error}
  {tapeL : Transitions initial endL} {tapeR : Transitions initial endR}
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) where
  constructor MkL3R65Capital
  0 originalDemand : L3R43PortableStaticDemand inputs
  0 originalProtocol : RegistrationProtocol key value world error
  0 originalAlignedL : AlignedTransitions name key world error value nameEq keyEq tapeL
  0 originalAlignedR : AlignedTransitions name key world error value nameEq keyEq tapeR
  0 originalDisciplineL : RegistrationDiscipline originalProtocol nameEq tapeL
  0 originalDisciplineR : RegistrationDiscipline originalProtocol nameEq tapeR
  0 originalValid : registryWellFormed @{nameEq} @{keyEq} initial = True
  0 originalEmpty : bindings (registry initial) = []
  0 originalQuietL : quiet @{nameEq} @{keyEq} endL = True
  0 originalQuietR : quiet @{nameEq} @{keyEq} endR = True
  0 originalNoFailureL : noFailedFibers endL = True
  0 originalNoFailureR : noFailedFibers endR = True
  0 originalTotalL : TraceComponentsTotal nameEq keyEq tapeL
  0 originalTotalR : TraceComponentsTotal nameEq keyEq tapeR
  0 originalIndependentL : TraceIndependent name key world error value keyEq tapeL
  0 originalIndependentR : TraceIndependent name key world error value keyEq tapeR
