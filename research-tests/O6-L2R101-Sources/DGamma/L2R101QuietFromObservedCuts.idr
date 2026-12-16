module DGamma.L2R101QuietFromObservedCuts

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R32PhysicalCuts
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R101ObservedChildCut

%default total
%unbound_implicits off

||| Drop only the extra reads; retain the R74 native guard at every cut.
export
0 quietFromObservedCuts : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 seed, child : Component Bool (\_ => Unit) Unit String} ->
  {0 first, a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 past : Transitions first a} -> {0 tail : Transitions a z} ->
  (0 actual : NativeCutFacts (ObservedChildCut ne ke seed child) past tail) -> ReleaseQuietCuts ne ke seed past tail
quietFromObservedCuts NativeCutEnd = NativeCutEnd
quietFromObservedCuts (NativeCutStep reading later) = NativeCutStep (fst reading) (quietFromObservedCuts later)
