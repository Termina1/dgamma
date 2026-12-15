module DGamma.CP5L3R12RawDiscardIndex

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Compute the candidate index on a raw prefix. Treating every generated
||| birth as discarded here is a bookkeeping convention, not a certificate:
||| a plan must separately check activation and closing for each such step.
public export
l3r12RawDiscardIndex : (nameEq : DecEq Nat) -> (steps, ordinal : Nat) ->
  RegistrationIndexState Nat -> List (Action Nat Void (const Unit) Unit Void) ->
  RegistrationIndexState Nat
l3r12RawDiscardIndex nameEq Z ordinal index word = index
l3r12RawDiscardIndex nameEq (S steps) ordinal index [] = index
l3r12RawDiscardIndex nameEq (S steps) ordinal index (action :: rest) =
  l3r12RawDiscardIndex nameEq steps (S ordinal) (advance action) rest
  where
    advance : Action Nat Void (const Unit) Unit Void -> RegistrationIndexState Nat
    advance (OInsert child (ChildOf parent) component) =
      advanceDeletedRegistrationIndex @{nameEq} ordinal child parent component index
    advance ordinary = advanceRegistrationIndex @{nameEq} ordinal ordinary index
