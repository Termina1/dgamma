module DGamma.L2R83DropReleaseQuiet

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R32PhysicalCuts
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts

%default total
%unbound_implicits off

||| Drop a literal retained lead from a quiet certificate. The suffix
||| guard is still checked at each same indexed source, not a new scan.
export
0 dropReleaseQuiet : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed : Component key value world error} ->
  {first, start, pivot, final : SystemState name key value world error} ->
  (past : Transitions first start) -> (lead : Transitions start pivot) -> {tail : Transitions pivot final} ->
  (0 quiet : ReleaseQuietCuts ne ke seed past (appendTransitions lead tail)) ->
  ReleaseQuietCuts ne ke seed (appendTransitions past lead) tail
dropReleaseQuiet {ne} {ke} {seed} past NoTransitions {tail} quiet =
  replace {p = \run => ReleaseQuietCuts ne ke seed run tail} (sym (appendNoTransitionsRight past)) quiet
dropReleaseQuiet {ne} {ke} {seed} past (MoreTransitions edge rest) {tail} (NativeCutStep _ beyond) =
  replace {p = \run => ReleaseQuietCuts ne ke seed run tail}
    (appendTransitionsAssociative past (MoreTransitions edge NoTransitions) rest)
    (dropReleaseQuiet (appendTransitions past (MoreTransitions edge NoTransitions)) rest beyond)
