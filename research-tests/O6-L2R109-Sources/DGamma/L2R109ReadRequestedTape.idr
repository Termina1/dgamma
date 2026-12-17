module DGamma.L2R109ReadRequestedTape

import Data.List
import DGamma.Calculus
import DGamma.L2R75NativeRequests
import DGamma.L2R109RequestedTape

%default total
%unbound_implicits off

||| Read back the stored edges. The request proof does not run evaluators.
export
0 readRequestedTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> (run : Transitions a z) ->
  RequestedTape run (nativeRequests run)
readRequestedTape NoTransitions = RequestsEnd
readRequestedTape (MoreTransitions (Fired ne ke op tag checked) tail) =
  RequestsStep (Fired ne ke op tag checked) Refl Refl (readRequestedTape tail)
