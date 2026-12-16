module DGamma.L2R106UnslottedInput

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions

%default total
%unbound_implicits off

||| Supply the checked tape, its real runtime trail and the same initial
||| decision/validity/uniqueness premises as R105, but no request ordinal.
public export
record UnslottedInput (0 initialName : DecEq Nat) (0 initialKey : DecEq Bool)
    (0 initial : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkUnslottedInput
  0 tapeDestination : SystemState Nat Bool (\_ => Unit) Unit String
  checkedTape : Transitions initial tapeDestination
  availability : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) checkedTape
  0 initialValid : registryWellFormed @{initialName} @{initialKey} initial = True
  0 tapeUnique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit) initialName initialKey checkedTape
