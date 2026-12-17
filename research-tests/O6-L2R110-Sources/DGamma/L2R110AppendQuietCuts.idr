module DGamma.L2R110AppendQuietCuts

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R32PhysicalCuts
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts

%default total
%unbound_implicits off

||| Extend native cut facts on a real appended tape. At the join, the
||| continuation gets the exact prefix accumulated by the native cursor.
export
0 appendQuietCuts : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (seed : Component key value world error) ->
  {first, a, mid, z : SystemState name key value world error} ->
  (past : Transitions first a) -> (front : Transitions a mid) -> (tail : Transitions mid z) ->
  (0 before : ReleaseQuietCuts ne ke seed past front) ->
  (0 after : (cursor : Transitions first mid) -> ReleaseQuietCuts ne ke seed cursor tail) ->
  ReleaseQuietCuts ne ke seed past (appendTransitions front tail)
appendQuietCuts ne ke seed past NoTransitions tail NativeCutEnd after = after past
appendQuietCuts ne ke seed past (MoreTransitions edge rest) tail (NativeCutStep quiet remaining) after =
  NativeCutStep quiet (appendQuietCuts ne ke seed (appendTransitions past (MoreTransitions edge NoTransitions)) rest tail remaining after)
