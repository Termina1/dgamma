module DGamma.L2R81RebaseReleaseQuiet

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

||| Reindex only the history argument of the source-local guard. The
||| suffix and every source state/action pair in it are unchanged.
export
0 rebaseReleaseQuiet : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (seed : Component key value world error) ->
  {first, alternate, pivot, final : SystemState name key value world error} ->
  {left : Transitions first pivot} -> {right : Transitions alternate pivot} ->
  {tail : Transitions pivot final} ->
  (0 quiet : ReleaseQuietCuts ne ke seed left tail) -> ReleaseQuietCuts ne ke seed right tail
rebaseReleaseQuiet ne ke seed NativeCutEnd = NativeCutEnd
rebaseReleaseQuiet ne ke seed (NativeCutStep rejects later) = NativeCutStep rejects (rebaseReleaseQuiet ne ke seed later)
