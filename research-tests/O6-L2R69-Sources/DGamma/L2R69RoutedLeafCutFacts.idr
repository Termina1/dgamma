module DGamma.L2R69RoutedLeafCutFacts

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R32NativeBarriers
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32ProductionCut
import DGamma.L2R32RouteBirths
import DGamma.L2R69ExtendedRootless
import DGamma.L2R69NativeCutAppend
import DGamma.L2R69RootlessCuts
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the real routed leaf removals and terminal roots. At the
||| first root cut the exact last departing child still held the key;
||| later roots cross their preceding checked root input instead.
export
0 routedLeafCutFacts : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child, seed : name) ->
  (component : Component key value world error) -> (ambient : world) -> (source : Registry name key value world error) ->
  {initial, final : SystemState name key value world error} -> (past : Transitions initial (MkSystemState ambient source)) ->
  (siblings : List name) -> {roots : List (name, Component key value world error)} ->
  (fiber : Fiber name key value world error) -> (shared : key) ->
  (0 incoming : Elem shared (dependencies (componentProvisions component))) ->
  (0 held : Elem shared (dependencies (componentProvisions (fiberComponent fiber)))) ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (siblings ++ [child]) ((seed, component) :: roots) final) ->
  (0 split : LastRoutedLeaf name key world error value ne ke owner child ambient source fiber siblings ((seed, component) :: roots) final route) ->
  NativeCutFacts (RootBirthAtCut ne ke) past (releaseRouteTrace route)
routedLeafCutFacts {name} {key} {world} {error} {value} ne ke owner child seed component ambient source past siblings fiber shared incoming held route
  (MkLastRoutedLeaf atRelease before found parent last births owned install count exact) =
  replace {p = NativeCutFacts (RootBirthAtCut ne ke) past} exact
    (nativeCutAppend (RootBirthAtCut ne ke) past before (MoreTransitions lastEdge (rootRouteTrace births))
      (rootlessCuts ne ke past before (extendedRootless owned))
      (NativeCutStep (\_, _, same => case same of Refl impossible)
        (rootRouteBirthFacts ne ke (appendTransitions pre (MoreTransitions lastEdge NoTransitions)) births starts)))
  where
    0 pre : Transitions initial (MkSystemState ambient atRelease)
    pre = appendTransitions past before

    0 lastEdge : Transition {name} {key} {world} {error} {value}
      (MkSystemState ambient atRelease) (MkSystemState ambient (deleteBinding @{ne} child atRelease))
    lastEdge = Fired ne ke (ORemove child) ORemoveTag last

    0 starts : (n : name) -> (comp : Component key value world error) ->
      Elem (n, comp) [(seed, component)] -> ProductionBirthBarrier ne ke comp (appendTransitions pre (MoreTransitions lastEdge NoTransitions))
    starts _ _ Here = beforeRemoveBlocksBirth ne ke child component pre lastEdge Refl fiber found shared incoming held
    starts _ _ (There late) = absurd late
