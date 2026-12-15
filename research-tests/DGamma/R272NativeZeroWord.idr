module DGamma.R272NativeZeroWord

import DGamma.Calculus
import DGamma.CP3
import DGamma.R262NativeWord

%default total
%unbound_implicits off

||| Expose a physically empty segment, including equality of its two
||| dependent endpoints, not just absence of some filtered label.
public export
0 r272NativeZeroWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> (tape : Transitions first final) ->
  (0 empty : transitionCount tape = Z) -> R262NativeWord tape []
r272NativeZeroWord NoTransitions _ = R262NativeEnd
r272NativeZeroWord (MoreTransitions _ _) Refl impossible
