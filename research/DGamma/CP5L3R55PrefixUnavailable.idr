module DGamma.CP5L3R55PrefixUnavailable

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R52ViewProviderAt
import DGamma.CP5L3R55EdgeUnavailable
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a physical prefix, preserving each actual edge's membership
||| in the original full tape even as induction discards that prefix's head.
public export
0 l3r55PrefixUnavailable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last, start, capture : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (yielded : L3R48LocatedYield nameEq keyEq actor tape component view step rest) ->
  TraceIndependent name key world error value keyEq tape ->
  ((wanted : key) -> (atKey : Elem wanted (dependencies (componentDependencies component))) ->
    Not (l3r52ViewProviderAt view atKey = actor)) ->
  (prior : Transitions start capture) ->
  (0 embedded : {a, b : SystemState name key value world error} ->
    (edge : Transition a b) -> OccursIn edge prior -> OccursIn edge tape) ->
  ( (resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (dependencies (componentDependencies component)) view (registry start) = Nothing ->
      resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (dependencies (componentDependencies component)) view (registry capture) = Nothing),
    (resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (dependencies (componentDependencies component)) view (registry capture) = Nothing ->
      resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (dependencies (componentDependencies component)) view (registry start) = Nothing) )
l3r55PrefixUnavailable yielded independent distinct NoTransitions embedded = (id, id)
l3r55PrefixUnavailable yielded independent distinct (MoreTransitions edge later) embedded =
  case l3r55EdgeUnavailable yielded independent distinct edge (embedded edge OccursHere) of
    (forward, backward) =>
      case l3r55PrefixUnavailable yielded independent distinct later
        (\next, occurs => embedded next (OccursLater occurs)) of
        (restForward, restBackward) => (restForward . forward, backward . restBackward)
