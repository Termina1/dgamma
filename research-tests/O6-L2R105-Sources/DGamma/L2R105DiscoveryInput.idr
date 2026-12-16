module DGamma.L2R105DiscoveryInput

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions

%default total
%unbound_implicits off

||| Executable trial input. Its tape and availability trail are values;
||| validity and raw-name uniqueness use the unchanged initial decisions.
public export
record DiscoveryInput (0 initialName : DecEq Nat) (0 initialKey : DecEq Bool)
    (0 initial : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkDiscoveryInput
  0 inputDestination : SystemState Nat Bool (\_ => Unit) Unit String
  inputTape : Transitions initial inputDestination
  inputTrail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) inputTape
  inputSlot : Nat
  0 inputValid : registryWellFormed @{initialName} @{initialKey} initial = True
  0 inputUnique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit) initialName initialKey inputTape
