module DGamma.CP5L3R12AcceptExternalReadback

import DGamma.Calculus
import DGamma.CP5L3R12ExternalInputWord
import Decidable.Equality

%default total
%unbound_implicits off

||| Use a projection readback only to index the native external witness.
||| This transports a list of ordinal/action observations, never a tape.
public export
0 l3r12AcceptExternalReadback : {nameEq : DecEq Nat} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} -> {tape : Transitions first end} -> {ordinal : Nat} ->
  {expected : List (Nat, Action Nat Void (const Unit) Unit Void)} ->
  (observed : (events : List (Nat, Action Nat Void (const Unit) Unit Void) **
    L3R12ExternalInputWord nameEq ordinal tape events)) ->
  (0 readback : DPair.fst observed = expected) -> L3R12ExternalInputWord nameEq ordinal tape expected
l3r12AcceptExternalReadback {nameEq} {ordinal} {tape} (events ** witness) readback =
  replace {p = L3R12ExternalInputWord nameEq ordinal tape} readback witness
