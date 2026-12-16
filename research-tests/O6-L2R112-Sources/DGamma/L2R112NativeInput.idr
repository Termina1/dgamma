module DGamma.L2R112NativeInput

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions

%default total
%unbound_implicits off

||| No request coordinate. The stored runtime tape and production trail
||| share a destination. Initial decisions and validity never change.
public export
record NativeInput {name, key, world, error : Type} {value : key -> Type}
    (0 initialName : DecEq name) (0 initialKey : DecEq key)
    (initial : SystemState name key value world error) where
  constructor MkNativeInput
  destination : SystemState name key value world error
  tape : Transitions initial destination
  availability : DGamma.CP3.AvailabilityTrace name key world error value tape
  0 initialValid : registryWellFormed @{initialName} @{initialKey} initial = True
  0 tapeUnique : UniqueRawNameInsertions name key world error value initialName initialKey tape
