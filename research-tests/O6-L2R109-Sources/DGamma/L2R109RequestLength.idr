module DGamma.L2R109RequestLength

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R75NativeRequests

%default total
%unbound_implicits off

||| One request per checked native cell, including the two child controls.
export
0 requestLength : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> (run : Transitions a z) ->
  length (nativeRequests run) = transitionCount run
requestLength NoTransitions = Refl
requestLength (MoreTransitions (Fired ne ke op tag checked) tail) = cong S (requestLength tail)
