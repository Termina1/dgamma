module DGamma.L2R71NativeControlBlocksCut

import Data.Bool
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R32ProductionCut

%default total
%unbound_implicits off

||| Reject every proposed earlier cut whose crossed interval would contain
||| this native external input. The root Retire/Remove tests inspect their
||| own checked source rows, not their labels or any post-state registry.
export
0 nativeControlBlocksCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, c, d : SystemState name key value world error} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  (past : Transitions a b) -> (edge : Transition b c) -> (tail : Transitions c d) ->
  (0 rootInput : RootOrchestrationStep ne edge) -> (cut : Nat) -> (0 beforeInput : LTE cut (transitionCount past)) ->
  DGamma.CP3.rootCutCompatible name key world error value ne ke comp cut
    (productionTape (appendTransitions past (MoreTransitions edge tail))) = False
nativeControlBlocksCut {name} {key} {world} {error} {value} ne ke comp past edge tail rootInput cut beforeInput =
  productionCutInheritsFailure ne ke comp past (MoreTransitions edge tail)
    (firstRejects edge tail (classify edge rootInput)) cut beforeInput
  where
    0 classify : {before, after : SystemState name key value world error} -> (step : Transition before after) ->
      (0 rootStep : RootOrchestrationStep ne step) ->
      DGamma.CP3.rootInputAtSource name key world error value ne (transitionAction step) before = True
    classify step (RootInsertStep actual) = rewrite actual in Refl
    classify step (RootRetireStep _ found parent actual) = rewrite actual in rewrite found in rewrite parent in Refl
    classify step (RootRemoveStep _ found parent actual) = rewrite actual in rewrite found in rewrite parent in Refl

    0 firstRejects : {before, next, end : SystemState name key value world error} ->
      (step : Transition before next) -> (rest : Transitions next end) ->
      (0 input : DGamma.CP3.rootInputAtSource name key world error value ne (transitionAction step) before = True) ->
      DGamma.CP3.rootCutCompatible name key world error value ne ke comp 0 (productionTape (MoreTransitions step rest)) = False
    firstRejects {before} (Fired sourceNe sourceKe action tag checked) rest input =
      rewrite input in andFalseFalse (DGamma.CP3.rootDeclaredProvisionsFree name key world error value ke comp before)
