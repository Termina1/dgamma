module DGamma.L2R31EpisodePlacement

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.EqOrd
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R7PlacedCoverage
import DGamma.L2R18ReleaseInterval
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R31EpisodeScan
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked native births in their actual order. Each later birth
||| sees the very same earlier seed in its local history.
export
0 priorSeedOrdersRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) ->
  {first, boundary, source, final : SystemState name key value world error} ->
  (core : Transitions first boundary) -> {seen : List name} -> (0 present : Elem seed seen) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots source final) ->
  DGamma.L2R3Attached.OrderedForcedRootBundle ne owner core seen (rootRouteTrace route)
priorSeedOrdersRoute ne ke owner seed core present RootsDone = DGamma.L2R3Attached.ForcedBundleEnd
priorSeedOrdersRoute ne ke owner seed core present (RootStep root comp checked tail) =
  DGamma.L2R3Attached.ForcedBundleStep root comp (Fired ne ke (OInsert root Root comp) OInsertTag checked) (rootRouteTrace tail) Refl
    (DGamma.L2R3Attached.EarlierForcedRoot {earlier = seed} present) (priorSeedOrdersRoute ne ke owner seed core (There present) tail)

||| Begin with empty history: the first actual birth consumes the shared
||| declared key of the final child, not a purported earlier root.
export
0 releasedSeedOrdersRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) boundary final) ->
  DGamma.L2R3Attached.OrderedForcedRootBundle ne owner (releaseCore episode) [] (rootRouteTrace route)
releasedSeedOrdersRoute ne ke owner seed comp episode (RootStep _ _ checked tail) =
  DGamma.L2R3Attached.ForcedBundleStep seed comp (Fired ne ke (OInsert seed Root comp) OInsertTag checked) (rootRouteTrace tail) Refl
    (DGamma.L2R3Attached.KeyReleased (episodeLocalRelease episode))
    (priorSeedOrdersRoute ne ke owner seed (releaseCore episode) Here tail)

||| Old birth-only attachment on the literal terminal tape. There is no
||| trailing native step, only a count-neutral empty continuation.
export
0 locatedEpisodeRootTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) boundary final) ->
  (0 active : supportedActiveAt @{ne} owner final = True) ->
  LocatedOpenEpisodeBlockAttached name key world error value ne ke owner
    (appendTransitions (episodePrefixTrace episode) (rootRouteTrace route))
locatedEpisodeRootTail ne ke owner seed comp {final} episode route active =
  MkLocatedOpenEpisodeBlockAttached (beforeBegin episode) (afterBegin episode) final
    (priorToBegin episode) (checkedBegin episode) (appendTransitions (releaseCore episode) (rootRouteTrace route))
    (appendInstalledTrace (releaseCore episode) (rootRouteTrace route) (episodeInstalledCore episode)
      (installedOverRootRoute ne ke owner route (installedAtTraceEnd (episodeInstalledCore episode))))
    (AttachedWithRoots (releaseCore episode) (episodeOwnedCore episode) (rootRouteTrace route)
      (releasedSeedOrdersRoute ne ke owner seed comp episode route))
    NoTransitions (noPriorLife episode) NoLifecycleByEnd active
    (trans (cong (\body => appendTransitions (priorToBegin episode) (MoreTransitions (beginTransition (checkedBegin episode)) body))
      (identity (appendTransitions (releaseCore episode) (rootRouteTrace route))))
      (sym (appendTransitionsAssociative (priorToBegin episode)
        (MoreTransitions (beginTransition (checkedBegin episode)) (releaseCore episode)) (rootRouteTrace route))))
  where
    0 identity : {source, end : SystemState name key value world error} ->
      (run : Transitions source end) -> appendTransitions run NoTransitions = run
    identity NoTransitions = Refl
    identity (MoreTransitions step rest) = cong (MoreTransitions step) (identity rest)

||| Exact scanned PlacedBundle after the release, retaining the physical
||| representative at the first birth and the entire consecutive fiber.
export
0 placeReleasedRootRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) boundary final) ->
  (0 active : supportedActiveAt @{ne} owner final = True) ->
  PlacedBundle name key world error value ne ke (routedEpisodeTrail ne ke owner comp episode route)
    (transitionCount (episodePrefixTrace episode))
placeReleasedRootRoute {name} {key} {world} {error} {value} ne ke owner seed comp {initial} {boundary} {final} episode {roots}
  (RootStep {middle} _ _ checked tail) active =
  MkPlacedBundle (OInsert seed Root comp) cut representative routeTrail Refl
    (trans (fst (rootRouteScans ne ke comp cut cut wholeRoute))
      (sym (routedEpisodeFiber ne ke owner seed comp episode wholeRoute)))
  where
    0 cut : Nat
    cut = transitionCount (episodePrefixTrace episode)
    0 wholeRoute : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) boundary final
    wholeRoute = RootStep seed comp checked tail
    0 routeTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (rootRouteTrace wholeRoute)
    routeTrail = nativeTrailOfChain (rootRouteTrace wholeRoute)
    0 representative : DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value ne ke
      (appendTransitions (episodePrefixTrace episode) (rootRouteTrace wholeRoute)) (OInsert seed Root comp) cut
    representative = DGamma.L2R3AttachedGap.MkAttachedBundleOccurrence owner
      (locatedEpisodeRootTail ne ke owner seed comp episode wholeRoute active)
      boundary (releaseCore episode) (episodeOwnedCore episode) (rootRouteTrace wholeRoute)
      (releasedSeedOrdersRoute ne ke owner seed comp episode wholeRoute) Refl
      (MkLocatedActionOccurrence boundary middle NoTransitions (Fired ne ke (OInsert seed Root comp) OInsertTag checked)
        (rootRouteTrace tail) Refl Refl)
      cut (episodePhysicalCut episode) (sym (plusZeroRightNeutral cut)) reflexive
      (gapHeadPositive cut (transitionCount (rootRouteTrace tail)))

||| Every real tail member gets its own frozen CP3 located occurrence,
||| not the representative's ordinal reused for another birth.
export
0 releasedRouteProductionCoverage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) boundary final) ->
  (0 active : supportedActiveAt @{ne} owner final = True) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (rootSpecCatalog (transitionCount (episodePrefixTrace episode)) ((seed, comp) :: roots))) ->
  DGamma.CP3.AttachedBundleOccurrence name key world error value ne ke
    (appendTransitions (episodePrefixTrace episode) (rootRouteTrace route))
    (OInsert (catalogRoot entry) Root (catalogComponent entry)) (catalogOrdinal entry)
releasedRouteProductionCoverage ne ke owner seed comp episode route active entry member =
  productionBundleMember (placedCatalogCoverage (placeReleasedRootRoute ne ke owner seed comp episode route active) entry
    (replace {p = Elem entry} (sym (routedEpisodeFiber ne ke owner seed comp episode route)) member))
