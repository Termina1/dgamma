module DGamma.L2R81TakeReleaseQuiet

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

||| Restrict a source-aware quiet certificate to a literal retained lead.
export
0 takeReleaseQuiet : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed : Component key value world error} ->
  {first, start, pivot, final : SystemState name key value world error} ->
  {past : Transitions first start} -> (lead : Transitions start pivot) -> {tail : Transitions pivot final} ->
  (0 quiet : ReleaseQuietCuts ne ke seed past (appendTransitions lead tail)) -> ReleaseQuietCuts ne ke seed past lead
takeReleaseQuiet NoTransitions quiet = NativeCutEnd
takeReleaseQuiet (MoreTransitions _ rest) (NativeCutStep here later) = NativeCutStep here (takeReleaseQuiet rest later)
