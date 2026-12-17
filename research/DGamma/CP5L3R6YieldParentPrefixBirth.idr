module DGamma.CP5L3R6YieldParentPrefixBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked yielding parent's insertion inside the literal prefix
||| of its child's birth. The prefix is not a hypothetical replay segment.
export
0 l3r6YieldParentPrefixBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration child parent component trace) ->
  (observed : ParentRegistrationYield protocol nameEq parent component (registrationBefore birth)) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  (bindings (registry initial) = []) ->
  LocatedActionOccurrence
    (OInsert parent (fiberParent (parentFiberAtYield observed)) (fiberComponent (parentFiberAtYield observed)))
    (beforeRegistration birth)
l3r6YieldParentPrefixBirth {name} {key} {world} {error} {value}
  nameEq keyEq {parent} birth observed aligned empty =
    rawMetadataBirthAtPrefix name key world error value nameEq keyEq
      (beforeRegistration birth) (beforeRegistration birth) NoTransitions
      (currentBirthTraceAppendEmpty name key world error value (beforeRegistration birth))
      (fst (alignedAppendSplit (beforeRegistration birth)
        (MoreTransitions (registrationTransition birth) (afterRegistration birth))
        (replace {p = AlignedTransitions name key world error value nameEq keyEq}
          (sym (registrationDecomposition birth)) aligned)))
      empty parent (parentFiberAtYield observed) (parentFoundAtYield observed)
