module DGamma.R262NativeWord

import DGamma.Calculus

%default total
%unbound_implicits off

||| Labels tied to successive actual edges of a dependent trace segment.
||| Every constructor keeps its native edge and that edge's exact labels.
public export
data R262NativeWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  Transitions first last -> List (Action name key value world error, RuleTag) -> Type where
  R262NativeEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {cut : SystemState name key value world error} ->
    R262NativeWord (NoTransitions {state = cut}) []
  R262NativeStep : {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, middle, last : SystemState name key value world error} ->
    (edge : Transition first middle) -> (rest : Transitions middle last) ->
    {request : Action name key value world error} -> {tag : RuleTag} ->
    {word : List (Action name key value world error, RuleTag)} ->
    (0 action : transitionAction edge = request) -> (0 rule : transitionTag edge = tag) ->
    (0 later : R262NativeWord rest word) ->
    R262NativeWord (MoreTransitions edge rest) ((request, tag) :: word)
