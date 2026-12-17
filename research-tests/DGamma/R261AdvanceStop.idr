module DGamma.R261AdvanceStop

import DGamma.Calculus

%default total
%unbound_implicits off

||| The negative scan path consists only of admitted Iter heads and then
||| either exhaustion or one specific, refused native head. There is no
||| constructor for scanning past a Finish or over an orchestration cell.
public export
data R261AdvanceStop : {name, key, world, error : Type} -> {value : key -> Type} ->
  (owner : name) -> {first, final : SystemState name key value world error} -> Transitions first final -> Type where
  R261StoppedAtEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {owner : name} -> {state : SystemState name key value world error} ->
    R261AdvanceStop owner (NoTransitions {state})
  R261StoppedAtHead : {name, key, world, error : Type} -> {value : key -> Type} ->
    {owner : name} -> {first, next, final : SystemState name key value world error} ->
    (edge : Transition first next) -> (rest : Transitions next final) ->
    (0 refused : (transitionAction edge = LAdvance owner,
      Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag)) -> Void) ->
    R261AdvanceStop owner (MoreTransitions edge rest)
  R261StoppedAfterIter : {name, key, world, error : Type} -> {value : key -> Type} ->
    {owner : name} -> {first, next, final : SystemState name key value world error} ->
    (edge : Transition first next) -> (rest : Transitions next final) ->
    (0 request : transitionAction edge = LAdvance owner) -> (0 rule : transitionTag edge = LIterTag) ->
    R261AdvanceStop owner rest -> R261AdvanceStop owner (MoreTransitions edge rest)
