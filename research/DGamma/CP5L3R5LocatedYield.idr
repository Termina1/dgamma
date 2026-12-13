module DGamma.CP5L3R5LocatedYield

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Drop only the occurrence's own physical prefix. The remaining head of
||| original registration provenance authenticates its actual catalog yield.
export
0 l3r5LocatedYield :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration child parent component trace) ->
  (0 provenance : RegistrationProvenance protocol nameEq trace) ->
  ParentRegistrationYield protocol nameEq parent component (registrationBefore birth)
l3r5LocatedYield {name} {key} {world} {error} {value} protocol nameEq {child} {parent} {component}
  (MkLocatedGeneratedRegistration before afterState priorTrace step suffix exact decomposition) provenance =
    walk priorTrace (replace {p = RegistrationProvenance protocol nameEq} (sym decomposition) provenance)
  where
    0 walk : {first : SystemState name key value world error} ->
      (prior : Transitions first before) ->
      RegistrationProvenance protocol nameEq (appendTransitions prior (MoreTransitions step suffix)) ->
      ParentRegistrationYield protocol nameEq parent component before
    walk NoTransitions (RegistrationProvenanceStep _ _ current _) =
      replace {p = \action => RegistrationStepProvenance protocol nameEq action before} exact current
    walk (MoreTransitions _ tail) (RegistrationProvenanceStep _ _ _ later) = walk tail later
