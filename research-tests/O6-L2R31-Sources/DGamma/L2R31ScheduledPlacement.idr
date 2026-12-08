module DGamma.L2R31ScheduledPlacement

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionPlanSuccess
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6Phase
import DGamma.L2R18HistoryCut
import DGamma.L2R18ReleaseInterval
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import DGamma.L2R30RouteWords
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31EpisodeScan
import DGamma.L2R31EpisodePlacement
import DGamma.L2R31EpisodePhases
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The full native terminal fiber is scanned on the same tape as the native
||| attachment, original PlacedBundle, and per-root structural certificates.
public export
record ScannedTerminalGroup (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name) (roots : List (name, Component key value world error))
  {initial, final : SystemState name key value world error} (run : Transitions initial final) where
  constructor MkScannedTerminalGroup
  terminalTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run
  terminalAnchor : Nat
  0 terminalFiber : placedRootsAt ne ke terminalTrail terminalAnchor = rootSpecCatalog terminalAnchor roots
  0 terminalBlock : LocatedOpenEpisodeBlock name key world error value ne ke owner run
  0 terminalPlacedBundle : PlacedBundle name key world error value ne ke terminalTrail terminalAnchor
  0 terminalPhase : (entry : RootCatalogEntry name key world error value) ->
    (0 member : Elem entry (rootSpecCatalog terminalAnchor roots)) ->
    ForcedRootPhase name key world error value ne ke terminalTrail entry
  0 terminalMember : (entry : RootCatalogEntry name key world error value) ->
    (0 member : Elem entry (rootSpecCatalog terminalAnchor roots)) ->
    DGamma.CP3.AttachedBundleOccurrence name key world error value ne ke run
      (OInsert (catalogRoot entry) Root (catalogComponent entry)) (catalogOrdinal entry)

||| Compose the exact group, attached block, and phase family at the source
||| of an actual episode and its checked nonempty root-only continuation.
export
0 scanEpisodeTerminalGroup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) boundary final) ->
  (0 active : supportedActiveAt @{ne} owner final = True) ->
  ScannedTerminalGroup name key world error value ne ke owner ((seed, comp) :: roots)
    (appendTransitions (episodePrefixTrace episode) (rootRouteTrace route))
scanEpisodeTerminalGroup ne ke owner seed comp episode route active =
  MkScannedTerminalGroup (routedEpisodeTrail ne ke owner comp episode route) (transitionCount (episodePrefixTrace episode))
    (routedEpisodeFiber ne ke owner seed comp episode route)
    (productionAttachedBlock (locatedEpisodeRootTail ne ke owner seed comp episode route active))
    (placeReleasedRootRoute ne ke owner seed comp episode route active)
    (releasedRoutePhase ne ke owner seed comp episode route)
    (releasedRouteProductionCoverage ne ke owner seed comp episode route active)
