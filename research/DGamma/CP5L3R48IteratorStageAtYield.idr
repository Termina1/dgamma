module DGamma.CP5L3R48IteratorStageAtYield

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual located native yield is a Definition-60 stage at the
||| currently executed head, not an arbitrary reachable future continuation.
public export
0 l3r48IteratorStageAtYield :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {initial, finalState : SystemState name key value world error} -> {tape : Transitions initial finalState} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  L3R48LocatedYield nameEq keyEq actor tape component view step rest ->
  IteratorStage name key world error value actor tape
l3r48IteratorStageAtYield {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {component} {view} {step} {rest} yielded =
  StageFromAdvance nameEq keyEq actor (nativeTag (atYieldNative yielded)) (nativeChecked (atYieldNative yielded))
    (replace {p = \edge => OccursIn edge tape} (nativeEdgeExact (atYieldNative yielded))
      (replace {p = \whole => OccursIn (locatedTransition (atYieldOccurrence yielded)) whole}
        (actionOccurrenceDecomposition (atYieldOccurrence yielded))
        (inAppended (beforeActionOccurrence (atYieldOccurrence yielded))
          (locatedTransition (atYieldOccurrence yielded)) (afterActionOccurrence (atYieldOccurrence yielded)))))
    (MkFiber component (nativeParent (atYieldNative yielded)) (nativeBit (atYieldNative yielded))
      (nativeTable (atYieldNative yielded)) (Reloading (step :: rest) (atYieldPriorUndo yielded) view))
    (nativeSource (atYieldNative yielded)) (step :: rest) (atYieldPriorUndo yielded) view Refl step rest SuffixHere
  where
    0 inAppended : {a, b, c, d : SystemState name key value world error} ->
      (prior : Transitions a b) -> (edge : Transition b c) -> (later : Transitions c d) ->
      OccursIn edge (appendTransitions prior (MoreTransitions edge later))
    inAppended NoTransitions edge later = OccursHere
    inAppended (MoreTransitions earlier prior) edge later = OccursLater (inAppended prior edge later)
