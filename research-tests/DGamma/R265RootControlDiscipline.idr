module DGamma.R265RootControlDiscipline

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19CartesianInsertionSpike
import DGamma.CP5O19ExpandedControlControlSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| On the real reached pair use its original pending-root rank and the
||| exact right control. No guessed child-generation capital is needed.
public export
0 r265RootControlDiscipline : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, first, middle, last, final : SystemState name key value world error} ->
  (source : Transitions initial final) -> (front : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) -> (rest : Transitions last final) ->
  appendTransitions front (MoreTransitions left (MoreTransitions right rest)) = source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (root : name) -> (payload : Component key value world error) -> transitionAction left = OInsert root Root payload ->
  {child : name} -> {action : Action name key value world error} -> (control : O19LocalControl child action) ->
  transitionAction right = action -> RegistrationDiscipline protocol nameEq (MoreTransitions left (MoreTransitions right NoTransitions))
r265RootControlDiscipline protocol nameEq keyEq {first} source front left right rest split bundle root payload rootLabel control request =
  RegistrationDisciplineStep left (MoreTransitions right NoTransitions)
    (replace {p = \label => RegistrationStepDiscipline protocol nameEq label first (MoreTransitions right NoTransitions)}
      (sym rootLabel) (replace {p = \label => RegistrationStepProvenance protocol nameEq label first} rootLabel
        (o19ProvenanceAtOccurrence protocol nameEq source left
          (replace {p = OccursIn left} split (o19PairOccurrence front left right rest left OccursHere))
          (replayProvenance bundle))))
    (RegistrationDisciplineStep right NoTransitions (o19ControlStepDiscipline protocol nameEq _ control right NoTransitions request)
      RegistrationDisciplineEnd)
