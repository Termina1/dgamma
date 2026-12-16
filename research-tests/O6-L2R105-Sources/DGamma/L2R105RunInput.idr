module DGamma.L2R105RunInput

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R103PhysicalDiscoveryResult
import DGamma.L2R103DiscoverCertifiedRelocation
import DGamma.L2R105DiscoveryInput

%default total
%unbound_implicits off

||| One actual R103 execution, on this exact tape, runtime trail and
||| requested ordinal, with the original initial-state dictionaries.
export
runInput : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (request : DiscoveryInput initialName initialKey initial) ->
  PhysicalDiscoveryResult ne ke (inputTape request) (inputSlot request)
runInput ne ke {initialName} {initialKey} request =
  discoverCertifiedRelocation ne ke (inputTape request) (inputTrail request) (inputSlot request)
    {initialName} {initialKey} (inputValid request) (inputUnique request)
