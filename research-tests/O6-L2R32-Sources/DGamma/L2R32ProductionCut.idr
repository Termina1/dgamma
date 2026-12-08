module DGamma.L2R32ProductionCut

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Build the production (not the namesake research) tape from a native prefix.
public export
0 productionTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} ->
  (run : Transitions first final) -> DGamma.CP3.AvailabilityTrace name key world error value run
productionTape {first} NoTransitions = DGamma.CP3.AvailabilityEnd first
productionTape {first} (MoreTransitions step rest) = DGamma.CP3.AvailabilityStep first step rest (productionTape rest)
