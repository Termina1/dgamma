module DGamma.L2R76NativeResidualAppend

import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R76NativeResidual

%default total
%unbound_implicits off

||| Drop exactly the supplied prefix on the whole tape, keeping the real
||| midpoint and native suffix rather than just its action word.
export
0 nativeResidualAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, mid, last : SystemState name key value world error} ->
  (prior : Transitions first mid) -> (tail : Transitions mid last) ->
  nativeResidual (transitionCount prior) (appendTransitions prior tail) = Just (mid ** tail)
nativeResidualAppend NoTransitions tail = Refl
nativeResidualAppend (MoreTransitions _ rest) tail = nativeResidualAppend rest tail
