module DGamma.CP5L3R20GeneratedInsertions

import DGamma.Calculus

%default total
%unbound_implicits off

||| Enumerate generated insertion stamps in a native action word.
||| No endpoint residency or eligibility is inferred from this census.
public export
l3r20GeneratedInsertions : Nat -> List (Action Nat Void (const Unit) Unit Void) -> List (Nat, Nat)
l3r20GeneratedInsertions _ [] = []
l3r20GeneratedInsertions at (OInsert actor (ChildOf _) _ :: rest) =
  (actor, at) :: l3r20GeneratedInsertions (S at) rest
l3r20GeneratedInsertions at (_ :: rest) = l3r20GeneratedInsertions (S at) rest
