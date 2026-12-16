module DGamma.CP5L3R64ExactHeadRun

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61ForwardTransformation
import DGamma.CP5L3R61Stage
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the already defined run of a certified matched letter as the R58
||| generator at its native occurrence. Preserve the projected input and
||| observed image unchanged; this does not replay a physical edge.
public export
0 l3r64ExactHeadRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (yielded : L3R48LocatedYield nameEq keyEq actor whole component view step rest) ->
  (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence (atYieldOccurrence yielded))) ->
  (label : L3R61Forward whole) ->
  (0 literal : label = MkL3R61Forward nameEq keyEq actor component view step rest (atYieldOccurrence yielded) (atYieldPriorUndo yielded)
    (L3R61Matched nameEq keyEq actor (atYieldOccurrence yielded) component view step rest (atYieldPriorUndo yielded) (atYieldNative yielded)) stamp) ->
  {input, image : EffectState name key value world} ->
  (0 ran : runTraceEffectTransformation (l3r61ForwardTransformation label) input = Just image) ->
  runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield yielded))) input = Just image
l3r64ExactHeadRun (MkL3R48LocatedYield located undo native) _ _ literal {input} {image} ran =
  replace {p = \letter => runTraceEffectTransformation (l3r61ForwardTransformation letter) input = Just image} literal ran
