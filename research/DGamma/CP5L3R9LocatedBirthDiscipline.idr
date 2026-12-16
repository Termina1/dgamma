module DGamma.CP5L3R9LocatedBirthDiscipline

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the trace discipline at the classified Insert itself, preserving
||| both the native yield and the retirement-before-recovery suffix witness.
export
0 l3r9LocatedBirthDiscipline :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration child parent component trace) ->
  (0 discipline : RegistrationDiscipline protocol nameEq trace) ->
  (ParentRegistrationYield protocol nameEq parent component (registrationBefore birth),
   ChildRetirementProvenance parent child (afterRegistration birth))
l3r9LocatedBirthDiscipline protocol nameEq {child} {parent} {component}
  (MkLocatedGeneratedRegistration before afterState priorTrace step suffix exact decomposition) discipline =
    walk priorTrace (replace {p = RegistrationDiscipline protocol nameEq} (sym decomposition) discipline)
  where
    0 walk : {first : SystemState name key value world error} ->
      (prior : Transitions first before) ->
      RegistrationDiscipline protocol nameEq (appendTransitions prior (MoreTransitions step suffix)) ->
      (ParentRegistrationYield protocol nameEq parent component before, ChildRetirementProvenance parent child suffix)
    walk NoTransitions (RegistrationDisciplineStep _ _ current _) =
      replace {p = \action => RegistrationStepDiscipline protocol nameEq action before suffix} exact current
    walk (MoreTransitions _ tail) (RegistrationDisciplineStep _ _ _ later) = walk tail later
