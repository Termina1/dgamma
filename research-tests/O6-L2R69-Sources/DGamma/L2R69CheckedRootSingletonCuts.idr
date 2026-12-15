module DGamma.L2R69CheckedRootSingletonCuts

import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32ProductionCut
import DGamma.L2R32RouteBirths
import Decidable.Equality

%default total
%unbound_implicits off

||| One actual root step at its actual source. The checked transition
||| provides the availability and freshness guards, and the previous
||| edge (or origin) provides the barrier.
export
0 checkedRootSingletonCuts : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {initial, before, after : SystemState name key value world error} ->
  (past : Transitions initial before) -> (root : name) -> (comp : Component key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (OInsert root Root comp) before = Just (tag, after)) ->
  (0 barrier : ProductionBirthBarrier ne ke comp past) ->
  NativeCutFacts (RootBirthAtCut ne ke) past (MoreTransitions (Fired ne ke (OInsert root Root comp) tag checked) NoTransitions)
checkedRootSingletonCuts ne ke past root comp tag checked barrier =
  NativeCutStep (alignedRootBirthFact ne ke past root comp tag checked barrier) NativeCutEnd
