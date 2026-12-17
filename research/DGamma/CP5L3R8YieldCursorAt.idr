module DGamma.CP5L3R8YieldCursorAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R8FiberYieldCursor
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the yield cursor using the actual registry lookup at a trace cut.
public export
l3r8YieldCursorAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> name -> SystemState name key value world error ->
  Maybe (List (Maybe Nat), List (Maybe Nat))
l3r8YieldCursorAt nameEq actor state =
  lookupFiber @{nameEq} actor (registry state) >>= l3r8FiberYieldCursor
