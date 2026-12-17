module DGamma.L2R76NativeWidthOne

import Data.DPair
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| A width-one tape exposes its actual typed edge. The proof does not
||| inspect or constrain the request, rule, or evaluator dictionaries.
export
0 nativeWidthOne : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> (run : Transitions first last) ->
  (0 width : transitionCount run = 1) ->
  (edge : Transition first last ** run = MoreTransitions edge NoTransitions)
nativeWidthOne NoTransitions Refl impossible
nativeWidthOne (MoreTransitions step NoTransitions) _ = (step ** Refl)
nativeWidthOne (MoreTransitions _ (MoreTransitions _ _)) Refl impossible
