module DGamma.CP5L3R13PacketRow

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r13PacketRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, end : SystemState name key value world error} ->
  {tape : Transitions first end} -> LocatedGeneratedOrchestration name key world error value nameEq tape ->
  (Nat, Bool, RegistrationGeneration name)
l3r13PacketRow packet =
  (locatedActionOrdinal (generatedOccurrence packet), generatedRemoval packet, generatedCurrent packet)
