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
