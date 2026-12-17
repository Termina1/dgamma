module DGamma.CP5L3R14TapeEvidence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R14StepEvidence
import Decidable.Equality

%default total
%unbound_implicits off

||| Only actual birth sites contribute entries. Each entry is indexed by
||| that native edge's own source and the actual remaining suffix.
public export
0 l3r14TapeEvidence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  RegistrationProtocol key value world error -> DecEq name -> Transitions first end -> List Type
l3r14TapeEvidence protocol nameEq NoTransitions = []
l3r14TapeEvidence protocol nameEq (MoreTransitions {first} edge suffix) =
  case transitionAction edge of
    OInsert child role component =>
      L3R14StepEvidence protocol nameEq (OInsert child role component) first suffix ::
        l3r14TapeEvidence protocol nameEq suffix
    _ => l3r14TapeEvidence protocol nameEq suffix
