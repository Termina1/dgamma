module DGamma.L2R76NativeResidual

import Data.DPair
import Data.Nat
import Decidable.Equality
import DGamma.Calculus

%default total
%unbound_implicits off

||| In proofs, follow a physical count in a native tape. The returned state and tail
||| retain their common index; an overrun cannot produce a boundary.
public export
0 nativeResidual : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  Nat -> Transitions first last -> Maybe (mid : SystemState name key value world error ** Transitions mid last)
nativeResidual {first} Z run = Just (first ** run)
nativeResidual (S count) NoTransitions = Nothing
nativeResidual (S count) (MoreTransitions _ tail) = nativeResidual count tail
