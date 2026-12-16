module DGamma.L2R106FiveTapeSearch

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R106FoundFive
import DGamma.L2R106NoRawFive

%default total
%unbound_implicits off

public export
data FiveTapeSearch : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> Transitions a z -> Type where
  TapeHasFive : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
    (slot : Nat) -> (0 found : FoundFive tape slot) -> FiveTapeSearch tape
  TapeLacksFive : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
    (0 absent : NoRawFive tape) -> FiveTapeSearch tape
