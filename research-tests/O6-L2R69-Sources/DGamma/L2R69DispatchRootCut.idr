module DGamma.L2R69DispatchRootCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32RouteBirths
import DGamma.L2R69LocatedSuffixCoordinate
import DGamma.L2R69PrefixFactForLocated
import Data.DPair
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Assign an actual root query to the side of a native append. Each
||| branch carries the root fact at the original prefix and edge, and
||| the suffix branch retains its exact local split and coordinate.
export
0 dispatchRootCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {initial, pivot, final : SystemState name key value world error} ->
  (left : Transitions initial pivot) -> (right : Transitions pivot final) ->
  (0 before : NativeCutFacts (RootBirthAtCut ne ke) NoTransitions left) ->
  (0 after : NativeCutFacts (RootBirthAtCut ne ke) left right) ->
  {root : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) (appendTransitions left right)) ->
  (Either (LT (locatedActionOrdinal birth) (transitionCount left) )
      (site : NativeSuffixLocation name key world error value left right birth **
        locatedActionOrdinal birth = transitionCount left + transitionCount (between site)),
   RootBirthAtCut ne ke (beforeActionOccurrence birth) (locatedTransition birth))
dispatchRootCut ne ke left right before after birth = case isLTE (transitionCount left) (locatedActionOrdinal birth) of
  Yes afterCut => (Right (locatedSuffixCoordinate left right birth afterCut),
    suffixFactForLocated (RootBirthAtCut ne ke) left right after birth afterCut)
  No earlier => (Left (notLTEImpliesGT earlier),
    prefixFactForLocated (RootBirthAtCut ne ke) NoTransitions left right before birth (notLTEImpliesGT earlier))
