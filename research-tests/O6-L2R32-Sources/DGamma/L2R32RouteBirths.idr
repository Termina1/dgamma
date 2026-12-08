module DGamma.L2R32RouteBirths

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R32ProductionCut
import DGamma.L2R32NativeBarriers
import DGamma.L2R32PhysicalCuts
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Reader dictionaries for the fields are the checked route's writers.
public export
0 RootBirthAtCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, before, after : SystemState name key value world error} ->
  Transitions initial before -> Transition before after -> Type
RootBirthAtCut {name} {key} {world} {error} {value} ne ke {before} past edge =
  (root : name) -> (comp : Component key value world error) ->
  transitionAction edge = OInsert root Root comp ->
  (DGamma.CP3.rootDeclaredProvisionsFree name key world error value ke comp before = True,
   lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry before) = Nothing,
   ProductionBirthBarrier ne ke comp past)

||| Form the fact for an actual aligned root insertion, not for an edge
||| selected by matching the root name or by comparing dictionary proofs.
export
0 alignedRootBirthFact : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, before, after : SystemState name key value world error} ->
  (past : Transitions initial before) -> (actor : name) -> (component : Component key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (OInsert actor Root component) before = Just (tag, after)) ->
  (0 barrier : ProductionBirthBarrier ne ke component past) ->
  RootBirthAtCut ne ke past (Fired ne ke (OInsert actor Root component) tag checked)
alignedRootBirthFact ne ke {before} {after} past actor component tag checked barrier root comp same =
  case same of
    Refl => case nativeProductionRootGuard ne ke actor component before after tag checked of
      (free, absent) => (free, absent, barrier)

||| An arbitrary nonempty checked root route has a physical placement fact
||| at every cursor. Only its FIRST birth needs the caller's last barrier.
export
0 rootRouteBirthFacts : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, before, final : SystemState name key value world error} ->
  (past : Transitions initial before) -> {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots before final) ->
  (0 barrier : (root : name) -> (comp : Component key value world error) ->
    Elem (root, comp) (take 1 roots) -> ProductionBirthBarrier ne ke comp past) ->
  NativeCutFacts (RootBirthAtCut ne ke) past (rootRouteTrace route)
rootRouteBirthFacts ne ke past RootsDone barrier = NativeCutEnd
rootRouteBirthFacts ne ke past (RootStep {middle} root comp checked later) barrier =
  NativeCutStep (alignedRootBirthFact ne ke past root comp OInsertTag checked (barrier root comp Here))
    (rootRouteBirthFacts ne ke (appendTransitions past
      (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag checked) NoTransitions)) later
      (\_, _, _ => AfterProductionBarrier past (Fired ne ke (OInsert root Root comp) OInsertTag checked) (Right Refl)))

||| Cover every physical root occurrence at/after this actual route cut.
||| Name, component, and both source and ordinal come from the native split.
export
0 earliestRootOnRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, pivot, final : SystemState name key value world error} ->
  (past : Transitions initial pivot) -> {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots pivot final) ->
  (0 firstBarrier : (root : name) -> (comp : Component key value world error) ->
    Elem (root, comp) (take 1 roots) -> ProductionBirthBarrier ne ke comp past) ->
  {root : name} -> {comp : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) (appendTransitions past (rootRouteTrace route))) ->
  (0 inTail : LTE (transitionCount past) (locatedActionOrdinal birth)) ->
  (DGamma.CP3.EarliestAvailableRootBirth name key world error value ne ke
    (appendTransitions past (rootRouteTrace route)) root comp birth,
   lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry (actionBeforeState birth)) = Nothing)
earliestRootOnRoute ne ke past route firstBarrier {root} {comp} birth inTail =
  case suffixFactForLocated (RootBirthAtCut ne ke) past (rootRouteTrace route)
    (rootRouteBirthFacts ne ke past route firstBarrier) birth inTail root comp (locatedAction birth) of
    (free, absent, barrier) => (earliestByImmediateBarrier ne ke birth free barrier, absent)

||| A nonempty terminal RootRoute after the native designated removal.
||| The first cut is blocked by the retired/inactive provider's held
||| declaration; each following cut is blocked by crossing a root input.
export
0 earliestAfterSharedRemove : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, before, pivot, final : SystemState name key value world error} ->
  (past : Transitions initial before) -> (child, seed : name) -> (component : Component key value world error) ->
  (edge : Transition before pivot) -> (0 removes : transitionAction edge = ORemove child) ->
  (fiber : Fiber name key value world error) -> (0 found : lookupFiber @{ne} child (registry before) = Just fiber) ->
  (shared : key) -> (0 incoming : Elem shared (dependencies (componentProvisions component))) ->
  (0 held : Elem shared (dependencies (componentProvisions (fiberComponent fiber)))) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, component) :: roots) pivot final) ->
  {root : name} -> {comp : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp)
    (appendTransitions (appendTransitions past (MoreTransitions edge NoTransitions)) (rootRouteTrace route))) ->
  (0 inside : LTE (transitionCount (appendTransitions past (MoreTransitions edge NoTransitions))) (locatedActionOrdinal birth)) ->
  (DGamma.CP3.EarliestAvailableRootBirth name key world error value ne ke _ root comp birth,
   lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry (actionBeforeState birth)) = Nothing)
earliestAfterSharedRemove ne ke past child seed component edge removes fiber found shared incoming held route birth inside =
  earliestRootOnRoute ne ke (appendTransitions past (MoreTransitions edge NoTransitions)) route starts birth inside
  where
    0 starts : (root : name) -> (comp : Component key value world error) ->
      Elem (root, comp) [(seed, component)] -> ProductionBirthBarrier ne ke comp (appendTransitions past (MoreTransitions edge NoTransitions))
    starts _ _ Here = beforeRemoveBlocksBirth ne ke child component past edge removes fiber found shared incoming held
    starts _ _ (There late) = absurd late

||| A root at slot zero is aligned with the actual native first edge;
||| no earlier cut exists, regardless of the remaining checked suffix.
export
0 rootAtNativeOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {first, next, final : SystemState name key value world error} ->
  (actor : name) -> (component : Component key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (OInsert actor Root component) first = Just (tag, next)) ->
  (tail : Transitions next final) -> {root : name} -> {comp : Component key value world error} ->
  (birth : LocatedActionOccurrence {initial = first} {finalState = final} (OInsert root Root comp)
    (MoreTransitions (Fired {before = first} {afterState = next} ne ke (OInsert actor Root component) tag checked) tail)) ->
  (0 origin : locatedActionOrdinal birth = 0) ->
  (DGamma.CP3.EarliestAvailableRootBirth name key world error value ne ke
    (MoreTransitions (Fired {before = first} {afterState = next} ne ke (OInsert actor Root component) tag checked) tail) root comp birth,
   lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry (actionBeforeState birth)) = Nothing)
rootAtNativeOrigin ne ke actor component tag checked tail {root} {comp}
  (MkLocatedActionOccurrence before after NoTransitions edge later label split) origin =
  case split of
    Refl => case alignedRootBirthFact ne ke NoTransitions actor component tag checked AtProductionOrigin root comp label of
      (free, absent, barrier) => (earliestByImmediateBarrier ne ke (MkLocatedActionOccurrence before after NoTransitions (Fired ne ke (OInsert actor Root component) tag checked) tail label Refl) free barrier, absent)
rootAtNativeOrigin ne ke actor component tag checked tail
  (MkLocatedActionOccurrence before after (MoreTransitions step rest) edge later label split) origin = absurd origin
