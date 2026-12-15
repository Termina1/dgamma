module DGamma.CP5L3R14StepEvidence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R14RetirePlan
import DGamma.CP5L3R14YieldEvidence
import Decidable.Equality

%default total
%unbound_implicits off

||| Input at a single native cut. Generated inserts carry the live source
||| observation and the successful retirement plan on the same suffix.
public export
0 L3R14StepEvidence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {afterState, finalState : SystemState name key value world error} ->
  RegistrationProtocol key value world error -> DecEq name -> Action name key value world error ->
  SystemState name key value world error -> Transitions afterState finalState -> Type
L3R14StepEvidence protocol nameEq (OInsert child Root component) before suffix =
  (rank : Nat ** registrationRank protocol component = Just rank)
L3R14StepEvidence protocol nameEq (OInsert child (ChildOf parent) component) before suffix =
  ( L3R14YieldEvidence protocol component (lookupFiber @{nameEq} parent (registry before)),
    (site : Nat ** l3r14RetirePlan nameEq parent child suffix = Just site))
L3R14StepEvidence protocol nameEq _ before suffix = ()
