module DGamma.L2R32ScheduledEarliest

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R18ReleaseInterval
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R32RouteBirths
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Coverage on the produced, whole native cursor. No claims are made here
||| for roots earlier than the cut, whose declarations/history may differ.
public export
record EarliestOnNativeTail
  (name, key, world, error : Type) (value : key -> Type) (ne : DecEq name) (ke : DecEq key)
  {initial, final : SystemState name key value world error} (run : Transitions initial final) (cut : Nat) where
  constructor MkEarliestOnNativeTail
  0 earliestNativeTailRoot : {root : name} -> {comp : Component key value world error} ->
    (birth : LocatedActionOccurrence (OInsert root Root comp) run) ->
    (0 inside : LTE cut (locatedActionOrdinal birth)) ->
    (DGamma.CP3.EarliestAvailableRootBirth name key world error value ne ke run root comp birth,
     lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry (actionBeforeState birth)) = Nothing)

||| Use the produced route's native last-Remove split. The earlier births
||| stay on the original common tape; the certifier covers all physical
||| roots in the nonempty suffix and leaves the earlier cases open.
export
0 earliestOnLastRoutedLeaf : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child, seed : name) -> (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  {initial, final : SystemState name key value world error} -> (common : Transitions initial (MkSystemState ambient source)) ->
  (siblings : List name) -> {roots : List (name, Component key value world error)} ->
  (fiber : Fiber name key value world error) -> (shared : key) ->
  (0 incoming : Elem shared (dependencies (componentProvisions component))) ->
  (0 held : Elem shared (dependencies (componentProvisions (fiberComponent fiber)))) ->
  (run : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (siblings ++ [child]) ((seed, component) :: roots) final) ->
  (0 split : LastRoutedLeaf name key world error value ne ke owner child ambient source fiber siblings ((seed, component) :: roots) final run) ->
  EarliestOnNativeTail name key world error value ne ke (appendTransitions common (releaseRouteTrace run))
    (S (transitionCount common + length siblings))
earliestOnLastRoutedLeaf {name} {key} {world} {error} {value} ne ke owner child seed component ambient source {initial} {final}
  common siblings {roots} fiber shared incoming held run (MkLastRoutedLeaf atRelease before found parent last births owned install count exact) =
  replace {p = \word => EarliestOnNativeTail name key world error value ne ke word (S (transitionCount common + length siblings))}
    exactWhole (MkEarliestOnNativeTail cover)
  where
    0 beforeLast : Transitions initial (MkSystemState ambient atRelease)
    beforeLast = appendTransitions common before
    0 lastEdge : Transition {name} {key} {world} {error} {value}
      (MkSystemState {name} {key} {world} {error} {value} ambient atRelease)
      (MkSystemState {name} {key} {world} {error} {value} ambient (deleteBinding {key = name} {value = FiberAt name key value world error} @{ne} child atRelease))
    lastEdge = Fired ne ke (ORemove child) ORemoveTag last
    0 exactWhole : appendTransitions (appendTransitions beforeLast (MoreTransitions lastEdge NoTransitions)) (rootRouteTrace births) =
      appendTransitions common (releaseRouteTrace run)
    exactWhole = trans (appendTransitionsAssociative beforeLast (MoreTransitions lastEdge NoTransitions) (rootRouteTrace births))
      (trans (appendTransitionsAssociative common before (MoreTransitions lastEdge (rootRouteTrace births))) (cong (appendTransitions common) exact))
    0 exactCount : transitionCount (appendTransitions beforeLast (MoreTransitions lastEdge NoTransitions)) = S (transitionCount common + length siblings)
    exactCount = trans (releaseAppendCount beforeLast (MoreTransitions lastEdge NoTransitions))
      (trans (sym (plusSuccRightSucc (transitionCount beforeLast) 0))
        (cong S (trans (plusZeroRightNeutral (transitionCount beforeLast))
          (trans (releaseAppendCount common before) (cong (transitionCount common +) count)))))
    0 cover : {root : name} -> {comp : Component key value world error} ->
      (birth : LocatedActionOccurrence (OInsert root Root comp)
        (appendTransitions (appendTransitions beforeLast (MoreTransitions lastEdge NoTransitions)) (rootRouteTrace births))) ->
      (0 inside : LTE (S (transitionCount common + length siblings)) (locatedActionOrdinal birth)) ->
      (DGamma.CP3.EarliestAvailableRootBirth name key world error value ne ke _ root comp birth,
       lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry (actionBeforeState birth)) = Nothing)
    cover birth inside = earliestAfterSharedRemove ne ke beforeLast child seed component lastEdge Refl fiber found shared incoming held births birth
      (replace {p = \n => LTE n (locatedActionOrdinal birth)} (sym exactCount) inside)

||| Consume the finite scheduler's actual reached route directly. There is
||| no separately evaluated target trace or unrestricted earlier-root claim.
export
0 earliestOnReachedReleaseRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child, seed : name) -> (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  {initial, final : SystemState name key value world error} -> (common : Transitions initial (MkSystemState ambient source)) ->
  (siblings : List name) -> {roots : List (name, Component key value world error)} ->
  (heldA : ReadyLeaf name key world error value ne owner child source) ->
  (roster : LeafRoster {name} {key} {world} {error} {value} ne owner source siblings) ->
  (0 uniqueA : Not (Elem child siblings)) ->
  (0 installed : installedAt {name} {key} {world} {error} {value} @{ne} owner (MkSystemState ambient source) = True) ->
  (shared : key) -> (0 incoming : Elem shared (dependencies (componentProvisions component))) ->
  (0 held : Elem shared (dependencies (componentProvisions (fiberComponent (leafFiber heldA))))) ->
  (run : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (siblings ++ [child]) ((seed, component) :: roots) final) ->
  EarliestOnNativeTail name key world error value ne ke (appendTransitions common (releaseRouteTrace run))
    (S (transitionCount common + length siblings))
earliestOnReachedReleaseRoute ne ke owner child seed component ambient source common siblings heldA roster uniqueA installed shared incoming held run =
  earliestOnLastRoutedLeaf ne ke owner child seed component ambient source common siblings (leafFiber heldA) shared incoming held run
    (splitLastRoutedLeaf ne ke owner child ambient source siblings heldA roster uniqueA installed run)
