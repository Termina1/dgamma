module DGamma.CP5L3R12CloseFromSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R12ReifyWordSite
import Decidable.Equality

%default total
%unbound_implicits off

||| Native closing evidence for this exact registration event. Opening the
||| index record exposes the event's raw parent without a cast on the tape.
public export
0 l3r12CloseFromSite : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} -> {tape : Transitions first end} ->
  {ordinal, child, parent, site : Nat} -> {component : Component Void (const Unit) Unit Void} ->
  (index : RegistrationIndexState Nat) -> (activation : RegistrationActivation Nat) ->
  (0 activated : eventParentActivation (registrationEventAt @{nameEq} ordinal index child parent component) = Just activation) ->
  L3R7CheckedWord nameEq keyEq word tape -> (0 closes : L3R10WordSite site word (LUnload parent)) ->
  DeletedClosingRegistration (registrationEventAt @{nameEq} ordinal index child parent component) tape
l3r12CloseFromSite (MkRegistrationIndexState live activations counts deleted) activation activated native closes =
  MkDeletedClosingRegistration activation activated (l3r12ReifyWordSite native closes)
