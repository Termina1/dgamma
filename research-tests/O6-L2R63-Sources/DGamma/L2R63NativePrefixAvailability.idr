module DGamma.L2R63NativePrefixAvailability

import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3

%default total
%unbound_implicits off

||| Use the frozen CP3 availability type, not the older research twin.
||| The prefix and its source states are the original checked execution.
public export
0 nativePrefixAvailability : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> (tape : Transitions first last) ->
  AvailabilityTrace name key world error value tape
nativePrefixAvailability {first} NoTransitions = AvailabilityEnd first
nativePrefixAvailability {first} (MoreTransitions edge rest) =
  AvailabilityStep first edge rest (nativePrefixAvailability rest)
