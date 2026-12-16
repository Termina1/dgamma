module DGamma.CP5L3R58ReadyLocated

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R58SpineReady
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the head to its measured original occurrence, not merely an
||| occurrence of an equal payload. The defining projections preserve
||| both before/after cuts and the native evaluator.
public export
0 l3r58ReadyLocated :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {isolated : EffectState name key value world} ->
  L3R58SpineReady nameEq keyEq actor whole component view step rest startUndo endUndo isolated ->
  L3R48LocatedYield nameEq keyEq actor whole component view step rest
l3r58ReadyLocated {startUndo} ready = MkL3R48LocatedYield
  (MkLocatedActionOccurrence (readyBefore ready) (readyAfter ready) (readyPrefix ready) (readyEdge ready) (readyTail ready)
    (cong transitionAction (nativeEdgeExact (readyNative ready))) (readySplit ready)) startUndo (readyNative ready)
