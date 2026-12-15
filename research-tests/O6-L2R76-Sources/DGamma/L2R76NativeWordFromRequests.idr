module DGamma.L2R76NativeWordFromRequests

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R75NativeRequests

%default total
%unbound_implicits off

||| The two projections agree on the very same indexed tape. This law
||| forgets tags, not source indices or operational obligations.
export
0 nativeWordFromRequests : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  nativeActionWord trail = map fst (nativeRequests run)
nativeWordFromRequests (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd _) = Refl
nativeWordFromRequests (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep _ (Fired _ _ action _ _) _ tail) =
  cong (action ::) (nativeWordFromRequests tail)
