module DGamma.L2R69PlacementFromCutFacts

import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32ProductionCut
import DGamma.L2R32RouteBirths
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Consume cut facts on the caller's own native birth, preserving its
||| exact source, prefix and edge. No equality of proof records, labels
||| as keys, or independently reconstructed destination is needed.
export
0 placementFromCutFacts : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {initial, pivot, final : SystemState name key value world error} ->
  (past : Transitions initial pivot) -> (tail : Transitions pivot final) ->
  (0 facts : NativeCutFacts (RootBirthAtCut ne ke) past tail) ->
  {root : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) (appendTransitions past tail)) ->
  (0 inside : LTE (transitionCount past) (locatedActionOrdinal birth)) ->
  (DGamma.CP3.EarliestAvailableRootBirth name key world error value ne ke
    (appendTransitions past tail) root component birth,
   lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry (actionBeforeState birth)) = Nothing)
placementFromCutFacts ne ke past tail facts {root} {component} birth inside =
  case suffixFactForLocated (RootBirthAtCut ne ke) past tail facts birth inside root component (locatedAction birth) of
    (free, absent, barrier) => (earliestByImmediateBarrier ne ke birth free barrier, absent)
