module DGamma.L2R77UnconsNative

import Data.DPair
import DGamma.Calculus

%default total
%unbound_implicits off

||| Equality of a nonempty native tape can be observed through this
||| indexed head/tail pair, retaining the actual shared intermediate.
public export
0 unconsNative : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> Transitions first last ->
  Maybe (mid : SystemState name key value world error ** (Transition first mid, Transitions mid last))
unconsNative NoTransitions = Nothing
unconsNative (MoreTransitions {middle} edge tail) = Just (middle ** (edge, tail))
