module DGamma.CP5L3R55EdgeUnavailable

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionFrameCore
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R52ViewProviderAt
import DGamma.CP5L3R55CommittedDemandFrame
import DGamma.CP5L3R55ForeignUnavailable
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| On a foreign edge use independence; on an own edge use the actual
||| table frame. Both branches evaluate the same descriptor's literal view.
public export
0 l3r55EdgeUnavailable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last, before, afterState : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (yielded : L3R48LocatedYield nameEq keyEq actor tape component view step rest) ->
  TraceIndependent name key world error value keyEq tape ->
  ((wanted : key) -> (atKey : Elem wanted (dependencies (componentDependencies component))) ->
    Not (l3r52ViewProviderAt view atKey = actor)) ->
  (edge : Transition before afterState) -> (0 occurs : OccursIn edge tape) ->
  ( (resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (dependencies (componentDependencies component)) view (registry before) = Nothing ->
      resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (dependencies (componentDependencies component)) view (registry afterState) = Nothing),
    (resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (dependencies (componentDependencies component)) view (registry afterState) = Nothing ->
      resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (dependencies (componentDependencies component)) view (registry before) = Nothing) )
l3r55EdgeUnavailable {nameEq} {keyEq} {actor} {component} {view} {before} {afterState}
    yielded independent distinct edge occurs =
  case decEq @{nameEq} actor (actionOwner (transitionAction edge)) of
    Yes same => case l3r55CommittedDemandFrame nameEq keyEq (dependencies (componentDependencies component)) view edge
      (\wanted, index, equalsOwner => distinct wanted index (trans equalsOwner (sym same))) of
        frame => (\missing => trans (sym frame) missing, \missing => trans frame missing)
    No foreignOwner => case l3r55ForeignUnavailable yielded independent edge occurs foreignOwner of
      (forward, backward) =>
        ( \missing => trans (sym (resolveEffectValuesProjected nameEq keyEq (dependencies (componentDependencies component)) view afterState))
            (forward (trans (resolveEffectValuesProjected nameEq keyEq (dependencies (componentDependencies component)) view before) missing)),
          \missing => trans (sym (resolveEffectValuesProjected nameEq keyEq (dependencies (componentDependencies component)) view before))
            (backward (trans (resolveEffectValuesProjected nameEq keyEq (dependencies (componentDependencies component)) view afterState) missing)) )
