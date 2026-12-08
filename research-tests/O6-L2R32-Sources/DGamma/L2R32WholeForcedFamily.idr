module DGamma.L2R32WholeForcedFamily

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R21Episode
import DGamma.L2R23ChainWord
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R31CausalAnchor
import DGamma.L2R31EpisodeScan
import DGamma.L2R31EpisodePhases
import DGamma.L2R31QuietPrefix
import DGamma.L2R32PrefixCausality
import DGamma.L2R32PrefixPhase
import DGamma.L2R32RemovalCatalog
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32ReleasePhaseFrame
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift tail phases from the actual native episode. Only literal split
||| equality transports the run index. No endpoint or label-only cast.
export
0 reachedFrameTailPhase : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  {initial, final : SystemState name key value world error} -> {whole : Transitions initial final} ->
  {roots : List (name, Component key value world error)} -> {anchor : Nat} ->
  (frame : RoutedReleasePhaseFrame name key world error value ne ke owner seed comp roots whole anchor) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  (entry : RootCatalogEntry name key world error value) -> (0 inTail : Elem entry (rootSpecCatalog anchor ((seed, comp) :: roots))) ->
  ForcedRootPhase name key world error value ne ke full entry
reachedFrameTailPhase {name} {key} {world} {error} {value} ne ke owner seed comp {initial} {final} {whole} {roots} {anchor} frame full entry inTail =
  replace {p = \tape => ForcedRootPhase name key world error value ne ke tape entry} (sym (nativeResearchTapeExact full))
    (replace {p = \run => ForcedRootPhase name key world error value ne ke (nativeTrailOfChain run) entry} (reachedSplit frame)
      (replace {p = \tape => ForcedRootPhase name key world error value ne ke tape entry}
        (nativeResearchTapeExact (routedEpisodeTrail ne ke owner comp (reachedEpisode frame) (reachedRoots frame)))
        (releasedRoutePhase ne ke owner seed comp (reachedEpisode frame) (reachedRoots frame) entry
          (replace {p = \n => Elem entry (rootSpecCatalog n ((seed, comp) :: roots))} (sym (reachedCut frame)) inTail))))
