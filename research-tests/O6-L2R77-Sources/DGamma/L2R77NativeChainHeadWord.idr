module DGamma.L2R77NativeChainHeadWord

import Data.List
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R26WordBirth

%default total
%unbound_implicits off

||| Supplementary action observation of the exact native continuation.
export
0 nativeChainHeadWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, last : SystemState name key value world error} ->
  (edge : Transition a b) -> (tail : Transitions b last) ->
  nativeActionWord (nativeTrailOfChain (MoreTransitions edge tail)) = transitionAction edge :: nativeActionWord (nativeTrailOfChain tail)
nativeChainHeadWord (Fired ne ke action tag checked) tail = Refl
