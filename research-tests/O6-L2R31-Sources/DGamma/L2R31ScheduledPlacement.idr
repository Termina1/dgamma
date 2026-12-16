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

||| Produce a scanned terminal group from the actual A-last route.
||| The exact split is inherited from its own route spine; only native
||| append associativity changes the spelling of the reached cursor.
||| A's held declaration and shared key are the original source evidence.
export
0 scanActualLastLeaf : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, a, seed : name) -> (comp : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) -> (siblings : List name) ->
  {roots : List (name, Component key value world error)} -> {initial, final : SystemState name key value world error} ->
  (stem : OpenBeforeSiblingReleases name key world error value ne ke owner initial (MkSystemState ambient source)) ->
  (aReady : ReadyLeaf name key world error value ne owner a source) ->
  LeafRoster {name} {key} {world} {error} {value} ne owner source siblings -> (0 uniqueA : Not (Elem a siblings)) ->
  (shared : key) -> (0 fromA : Elem shared (dependencies (componentProvisions (fiberComponent (leafFiber aReady))))) ->
  (0 fromSeed : Elem shared (dependencies (componentProvisions comp))) ->
  (run : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (siblings ++ [a]) ((seed, comp) :: roots) final) ->
  (0 active : supportedActiveAt {name} {key} {world} {error} {value} @{ne} owner final = True) ->
  ScannedTerminalGroup name key world error value ne ke owner ((seed, comp) :: roots)
    (appendTransitions (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem)))
      (releaseRouteTrace run))
scanActualLastLeaf {name} {key} {world} {error} {value} ne ke owner a seed comp ambient source siblings {roots} {initial} {final}
  stem aReady roster uniqueA shared fromA fromSeed run active =
  assemble (splitLastRoutedLeaf ne ke owner a ambient source siblings aReady roster uniqueA
    (installedAtTraceEnd (ownerInstalled stem)) run)
  where
    0 assemble : LastRoutedLeaf name key world error value ne ke owner a ambient source (leafFiber aReady) siblings ((seed, comp) :: roots) final run ->
      ScannedTerminalGroup name key world error value ne ke owner ((seed, comp) :: roots)
        (appendTransitions (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem)))
          (releaseRouteTrace run))
    assemble (MkLastRoutedLeaf atRelease before found parent last births owned install count exact) =
      replace {p = ScannedTerminalGroup name key world error value ne ke owner ((seed, comp) :: roots)} sameRun
        (scanEpisodeTerminalGroup ne ke owner seed comp releaseEpisode births active)
      where
        0 releaseEpisode : ReleaseEpisode name key world error value ne ke owner comp initial
          (MkSystemState ambient (deleteBinding @{ne} a atRelease))
        releaseEpisode = MkReleaseEpisode (priorState stem) (openedState stem) (MkSystemState ambient atRelease)
          (priorNative stem) (openedNative stem) (appendTransitions (ownerBody stem) before)
          a (leafFiber aReady) shared last (noEarlierOwnerLifecycle stem)
          (appendOwnedReleaseTrace before (ownerBodyGrammar stem) owned)
          (keepLifeBeforeReleaseSuffix before (ownerEarlierLife stem))
          (appendInstalledTrace (ownerBody stem) before (ownerInstalled stem) install)
          found parent fromA fromSeed
        0 sameRun : appendTransitions (episodePrefixTrace releaseEpisode) (rootRouteTrace births) =
          appendTransitions (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem)))
            (releaseRouteTrace run)
        sameRun = trans (appendTransitionsAssociative (priorNative stem)
          (MoreTransitions (beginTransition (openedNative stem)) (releaseCore releaseEpisode)) (rootRouteTrace births))
          (trans (cong (\segment => appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) segment))
            (trans (appendTransitionsAssociative (appendTransitions (ownerBody stem) before)
                (MoreTransitions (releaseEdge releaseEpisode) NoTransitions) (rootRouteTrace births))
              (trans (appendTransitionsAssociative (ownerBody stem) before (MoreTransitions (releaseEdge releaseEpisode) (rootRouteTrace births)))
                (cong (appendTransitions (ownerBody stem)) exact))))
            (sym (appendTransitionsAssociative (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem))
              (releaseRouteTrace run))))

||| Reorder once and certify that very native A-last result, not a second
||| invocation of P22 or equality to an independent normalizer. Includes
||| the exact old scanned placement and real phases only on the terminal
||| root group; it is not CanonicalInputPlacement or whole-prefix phase.
export
0 deferAndScanOwnedRoots : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, a, seed : name) -> (comp : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) -> (siblings : List name) ->
  {roots : List (name, Component key value world error)} -> {initial, final : SystemState name key value world error} ->
  (stem : OpenBeforeSiblingReleases name key world error value ne ke owner initial (MkSystemState ambient source)) ->
  (aReady : ReadyLeaf name key world error value ne owner a source) ->
  (roster : LeafRoster {name} {key} {world} {error} {value} ne owner source siblings) -> (0 uniqueA : Not (Elem a siblings)) ->
  (shared : key) -> (0 fromA : Elem shared (dependencies (componentProvisions (fiberComponent (leafFiber aReady))))) ->
  (0 fromSeed : Elem shared (dependencies (componentProvisions comp))) ->
  (original : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (a :: siblings) ((seed, comp) :: roots) final) ->
  (0 originalActive : supportedActiveAt {name} {key} {world} {error} {value} @{ne} owner final = True) ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient source) = True) ->
  (destination : SystemState name key value world error **
    reordered : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (siblings ++ [a]) ((seed, comp) :: roots) destination **
    (ReleaseBraid {name} {key} {world} {error} {value} ne (length siblings) {start = initial}
      (appendTransitions (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem)))
        (releaseRouteTrace original))
      (appendTransitions (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem)))
        (releaseRouteTrace reordered)),
     ScannedTerminalGroup name key world error value ne ke owner ((seed, comp) :: roots)
       (appendTransitions (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem)))
         (releaseRouteTrace reordered))))
deferAndScanOwnedRoots ne ke owner a seed comp ambient source siblings stem aReady roster uniqueA shared fromA fromSeed original originalActive valid =
  case deferRelease ne ke owner ambient source a siblings original aReady roster uniqueA valid of
    (destination ** route ** connected) =>
      (destination ** route **
        (braidWithNativePrefix (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem))) connected,
         scanActualLastLeaf ne ke owner a seed comp ambient source siblings stem aReady roster uniqueA shared fromA fromSeed route
           (trans (sym (activeByExtensional ne owner (braidExtensional ne connected))) originalActive)))
