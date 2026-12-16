module DGamma.L2R101RequestHead

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R75NativeRequests

%default total
%unbound_implicits off

||| Expose the request of an existing first transition, without evaluation.
export
0 requestHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, b, z : SystemState name key value world error} ->
  (edge : Transition a b) -> (tail : Transitions b z) ->
  nativeRequests (MoreTransitions edge tail) = (transitionAction edge, transitionTag edge) :: nativeRequests tail
requestHead (Fired _ _ _ _ _) tail = Refl
