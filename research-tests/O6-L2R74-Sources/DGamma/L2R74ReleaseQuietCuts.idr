module DGamma.L2R74ReleaseQuietCuts

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R32PhysicalCuts
import DGamma.L2R74ReleaseGuardFalse

%default total
%unbound_implicits off

||| Native, source-sensitive guard facts at each cursor of a suffix. The
||| seed is arbitrary and does not have to be the root that is moved.
public export
ReleaseQuietCuts : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> Component key value world error ->
  {initial, pivot, final : SystemState name key value world error} ->
  Transitions initial pivot -> Transitions pivot final -> Type
ReleaseQuietCuts ne ke seed past tail = NativeCutFacts (ReleaseGuardFalse ne ke seed) past tail
