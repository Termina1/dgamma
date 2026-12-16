module DGamma.CP5L3R55LocatedUnavailable

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R55StageUnavailable
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked native head descriptor at an arbitrary observation
||| state. Its view belongs to the descriptor, not to that state's registry.
public export
0 l3r55LocatedUnavailable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (yielded : L3R48LocatedYield nameEq keyEq actor tape component view step rest) ->
  (state : EffectState name key value world) ->
  ( (resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view state = Nothing ->
      iteratorStageOutcome (l3r48IteratorStageAtYield yielded) state = Nothing),
    (iteratorStageOutcome (l3r48IteratorStageAtYield yielded) state = Nothing ->
      resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view state = Nothing) )
l3r55LocatedUnavailable {nameEq} {keyEq} {actor} {component} {view} {step} {rest} yielded state =
  l3r55StageUnavailable nameEq keyEq actor component view step rest state
