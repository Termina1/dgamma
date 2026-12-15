module DGamma.L2R81FrameReplayQuiet

import Data.List.Quantifiers
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R32PhysicalCuts
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R75NativeRequests
import DGamma.L2R76SnapshotSuffixAction

%default total
%unbound_implicits off

||| On a reached replay tape, inspect each actual edge's action through
||| its native requests. Root Insert and Retire are not Remove releases.
||| This grammar is only for the suffix after the packet's actual Remove.
export
0 frameReplayQuiet : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (seed : Component key value world error) ->
  {initial, pivot, final : SystemState name key value world error} ->
  (past : Transitions initial pivot) -> (tail : Transitions pivot final) ->
  (0 allowed : All (\sig => SnapshotSuffixAction (fst sig)) (nativeRequests tail)) ->
  ReleaseQuietCuts ne ke seed past tail
frameReplayQuiet ne ke seed past NoTransitions [] = NativeCutEnd
frameReplayQuiet {name} {key} {world} {error} {value} ne ke seed {pivot} past
    (MoreTransitions {middle} edge@(Fired _ _ op _ _) later) (head :: rest) =
  NativeCutStep (reject head) (frameReplayQuiet ne ke seed (appendTransitions past (MoreTransitions edge NoTransitions)) later rest)
  where
    0 reject : {action : Action name key value world error} -> (0 known : SnapshotSuffixAction action) ->
      ownChildReleaseStep ne ke seed pivot action = False
    reject SnapshotRoot = Refl
    reject SnapshotRetire = Refl
