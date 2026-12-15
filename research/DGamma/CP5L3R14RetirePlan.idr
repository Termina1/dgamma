module DGamma.CP5L3R14RetirePlan

import DGamma.Calculus
import DGamma.CP5L3R9DecideRetireAction
import DGamma.CP5L3R14DecideRecoveryActor
import DGamma.CP5L3R14RecoveryActor
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Position of the real retirement in this exact suffix, if reached
||| without crossing a parent recovery edge.
public export
0 l3r14RetirePlan : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (parent, child : name) -> Transitions first end -> Maybe Nat
l3r14RetirePlan nameEq parent child NoTransitions = Nothing
l3r14RetirePlan nameEq parent child (MoreTransitions edge rest) =
  case l3r9DecideRetireAction nameEq child (transitionAction edge) of
    Yes _ => Just 0
    No _ => case l3r14DecideRecoveryActor nameEq
        (l3r14RecoveryActor (transitionAction edge) (transitionTag edge)) parent of
      Yes _ => Nothing
      No _ => map S (l3r14RetirePlan nameEq parent child rest)
