module DGamma.CP5L3R55LocatedOriginAvailable

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R51OccursBeforeAppend
import DGamma.CP5L3R52ViewProviderAt
import DGamma.CP5L3R55PrefixUnavailable
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The literal successful capture forces availability already at the
||| tape's first cut. The capability value need not be the same.
public export
0 l3r55LocatedOriginAvailable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (yielded : L3R48LocatedYield nameEq keyEq actor tape component view step rest) ->
  TraceIndependent name key world error value keyEq tape ->
  ((wanted : key) -> (atKey : Elem wanted (dependencies (componentDependencies component))) ->
    Not (l3r52ViewProviderAt view atKey = actor)) ->
  (initialCapability : DepValues key value (dependencies (componentDependencies component)) **
    resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
      (dependencies (componentDependencies component)) view (registry first) = Just initialCapability)
l3r55LocatedOriginAvailable {name} {key} {world} {error} {value} {nameEq} {keyEq} {first} {tape} {component} {view}
    yielded independent distinct =
  inspect (resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    (dependencies (componentDependencies component)) view (registry first)) Refl
  where
    0 embedded : {a, b : SystemState name key value world error} -> (edge : Transition a b) ->
      OccursIn edge (beforeActionOccurrence (atYieldOccurrence yielded)) -> OccursIn edge tape
    embedded edge occurs = replace {p = OccursIn edge} (actionOccurrenceDecomposition (atYieldOccurrence yielded))
      (l3r51OccursBeforeAppend (beforeActionOccurrence (atYieldOccurrence yielded))
        (MoreTransitions (locatedTransition (atYieldOccurrence yielded)) (afterActionOccurrence (atYieldOccurrence yielded))) occurs)

    0 inspect : (seen : Maybe (DepValues key value (dependencies (componentDependencies component)))) ->
      resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (dependencies (componentDependencies component)) view (registry first) = seen ->
      (initialCapability : DepValues key value (dependencies (componentDependencies component)) **
        resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
          (dependencies (componentDependencies component)) view (registry first) = Just initialCapability)
    inspect (Just capability) read = (capability ** read)
    inspect Nothing missing = case trans
      (sym (stageCapabilityRead (nativeEvaluation (atYieldNative yielded))))
      (fst (l3r55PrefixUnavailable yielded independent distinct
        (beforeActionOccurrence (atYieldOccurrence yielded)) embedded) missing) of Refl impossible
