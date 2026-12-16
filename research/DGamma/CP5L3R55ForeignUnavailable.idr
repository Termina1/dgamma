module DGamma.CP5L3R55ForeignUnavailable

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R51ForeignEdgeRead
import DGamma.CP5L3R55AgreementUnavailable
import DGamma.CP5L3R55LocatedUnavailable
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| For a fixed native head, unavailability is invariant across an actual
||| foreign edge anywhere on the same tape, including before that Begin.
public export
0 l3r55ForeignUnavailable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last, before, afterState : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (yielded : L3R48LocatedYield nameEq keyEq actor tape component view step rest) ->
  TraceIndependent name key world error value keyEq tape ->
  (edge : Transition before afterState) -> (0 occurs : OccursIn edge tape) ->
  Not (actor = actionOwner (transitionAction edge)) ->
  ( (resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view
        (projectEffectState @{nameEq} before) = Nothing ->
      resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view
        (projectEffectState @{nameEq} afterState) = Nothing),
    (resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view
        (projectEffectState @{nameEq} afterState) = Nothing ->
      resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view
        (projectEffectState @{nameEq} before) = Nothing) )
l3r55ForeignUnavailable {nameEq} {keyEq} {before} {afterState} yielded independent edge occurs distinct =
  case l3r55AgreementUnavailable (l3r51ForeignEdgeRead nameEq keyEq (l3r48IteratorStageAtYield yielded)
    independent edge occurs distinct) of
    (forward, backward) =>
      ( \missing => snd (l3r55LocatedUnavailable yielded (projectEffectState @{nameEq} afterState))
          (forward (fst (l3r55LocatedUnavailable yielded (projectEffectState @{nameEq} before)) missing)),
        \missing => snd (l3r55LocatedUnavailable yielded (projectEffectState @{nameEq} before))
          (backward (fst (l3r55LocatedUnavailable yielded (projectEffectState @{nameEq} afterState)) missing)) )
