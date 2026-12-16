module DGamma.CP5L3R22YieldAtRetainedCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R9LocatedBirthDiscipline
import DGamma.CP5L3R22LocateCutBirth
import DGamma.CP5L3R22RetainedCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the protocol yield from the trace discipline at the exact retained
||| birth. Neither the owning fiber, pending step, nor its tag is guessed.
public export
0 l3r22YieldAtRetainedCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {event : RegistrationEvent name key world error value} ->
  (cut : L3R22RetainedCut nameEq whole event) -> RegistrationDiscipline protocol nameEq whole ->
  ParentRegistrationYield protocol nameEq (eventParent event) (eventComponent event) (beforeBirth cut)
l3r22YieldAtRetainedCut {nameEq} {protocol} {event} cut discipline = case l3r22LocateCutBirth cut of
  (birth ** (_, atCut)) => replace
    {p = ParentRegistrationYield protocol nameEq (eventParent event) (eventComponent event)} atCut
    (fst (l3r9LocatedBirthDiscipline protocol nameEq birth discipline))
