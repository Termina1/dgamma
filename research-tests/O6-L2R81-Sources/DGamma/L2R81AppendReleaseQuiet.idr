module DGamma.L2R81AppendReleaseQuiet

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R32PhysicalCuts
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts

%default total
%unbound_implicits off

||| Append cut facts on adjacent source-indexed pieces of the actual tape.
export
0 appendReleaseQuiet : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed : Component key value world error} ->
  {first, start, pivot, final : SystemState name key value world error} ->
  (past : Transitions first start) -> (lead : Transitions start pivot) -> {tail : Transitions pivot final} ->
  (0 leading : ReleaseQuietCuts ne ke seed past lead) ->
  (0 trailing : ReleaseQuietCuts ne ke seed (appendTransitions past lead) tail) ->
  ReleaseQuietCuts ne ke seed past (appendTransitions lead tail)
appendReleaseQuiet {ne} {ke} {seed} past NoTransitions {tail} NativeCutEnd trailing =
  replace {p = \run => ReleaseQuietCuts ne ke seed run tail} (appendNoTransitionsRight past) trailing
appendReleaseQuiet {ne} {ke} {seed} past (MoreTransitions edge rest) {tail} (NativeCutStep here later) trailing =
  NativeCutStep here (appendReleaseQuiet (appendTransitions past (MoreTransitions edge NoTransitions)) rest later
    (replace {p = \run => ReleaseQuietCuts ne ke seed run tail}
      (sym (appendTransitionsAssociative past (MoreTransitions edge NoTransitions) rest)) trailing))
