module DGamma.CP5L3R37YieldAtNativeBirth

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Discipline of the actual original supplies unary yield and inverse
||| provenance at the recorded Insert. It asserts no cross-tape slot law.
public export
0 l3r37YieldAtNativeBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {child, parent : name} -> {component : Component key value world error} ->
  RegistrationDiscipline protocol nameEq tape ->
  (birth : LocatedGeneratedRegistration child parent component tape) ->
  (ParentRegistrationYield protocol nameEq parent component (registrationBefore birth),
   ChildRetirementProvenance parent child (afterRegistration birth))
l3r37YieldAtNativeBirth {nameEq} {protocol} {end} {child} {parent} {component}
    disciplined (MkLocatedGeneratedRegistration before afterState prior edge rest action split) =
  replace {p = \act => RegistrationStepDiscipline protocol nameEq act before rest} action
    (atCut prior edge rest (replace {p = RegistrationDiscipline protocol nameEq} (sym split) disciplined))
  where
    0 atCut : {start, hereState, next : SystemState name key value world error} ->
      (earlier : Transitions start hereState) -> (birthEdge : Transition hereState next) ->
      (later : Transitions next end) ->
      RegistrationDiscipline protocol nameEq (appendTransitions earlier (MoreTransitions birthEdge later)) ->
      RegistrationStepDiscipline protocol nameEq (transitionAction birthEdge) hereState later
    atCut NoTransitions _ _ (RegistrationDisciplineStep _ _ localRule _) = localRule
    atCut (MoreTransitions _ remaining) birthEdge later (RegistrationDisciplineStep _ _ _ continued) =
      atCut remaining birthEdge later continued
