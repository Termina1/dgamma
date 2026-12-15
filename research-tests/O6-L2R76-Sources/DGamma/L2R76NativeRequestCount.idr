module DGamma.L2R76NativeRequestCount

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R75NativeRequests

%default total
%unbound_implicits off

||| Request projection counts every native edge exactly once.
export
0 nativeRequestCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> (run : Transitions first last) ->
  length (nativeRequests run) = transitionCount run
nativeRequestCount NoTransitions = Refl
nativeRequestCount (MoreTransitions (Fired _ _ _ _ _) tail) = cong S (nativeRequestCount tail)
