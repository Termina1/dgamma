module DGamma.CP5L3R12ExternalRosterReadback

import DGamma.Calculus
import DGamma.CP5L3R12ExternalHeadFlag
import Decidable.Equality

%default total
%unbound_implicits off

||| Only position/action data is returned. The observer never constructs
||| or normalizes a Dec proof or an external correspondence.
public export
0 l3r12ExternalRosterReadback : {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  (nameEq : DecEq Nat) -> Nat -> Transitions first end -> List (Nat, Action Nat Void (const Unit) Unit Void)
l3r12ExternalRosterReadback nameEq site NoTransitions = []
l3r12ExternalRosterReadback nameEq site (MoreTransitions {first} step rest) =
  if l3r12ExternalHeadFlag nameEq first (transitionAction step)
    then (site, transitionAction step) :: l3r12ExternalRosterReadback nameEq (S site) rest
    else l3r12ExternalRosterReadback nameEq (S site) rest
