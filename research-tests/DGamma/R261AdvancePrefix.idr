module DGamma.R261AdvancePrefix

import DGamma.Calculus

%default total
%unbound_implicits off

||| Evidence on the literal body. Every Iter consumes its head; Finish
||| consumes its head and leaves its actual tail entirely unconstrained.
public export
data R261AdvancePrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  (owner : name) -> {first, final : SystemState name key value world error} ->
  Transitions first final -> List (Action name key value world error, RuleTag) -> Type where
  R261PrefixFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
    {owner : name} -> {first, middle, final : SystemState name key value world error} ->
    (edge : Transition first middle) -> (rest : Transitions middle final) ->
    (0 request : transitionAction edge = LAdvance owner) -> (0 rule : transitionTag edge = LFinishTag) ->
    R261AdvancePrefix owner (MoreTransitions edge rest) [(LAdvance owner, LFinishTag)]
  R261PrefixIter : {name, key, world, error : Type} -> {value : key -> Type} ->
    {owner : name} -> {first, middle, final : SystemState name key value world error} ->
    {word : List (Action name key value world error, RuleTag)} ->
    (edge : Transition first middle) -> (rest : Transitions middle final) ->
    (0 request : transitionAction edge = LAdvance owner) -> (0 rule : transitionTag edge = LIterTag) ->
    R261AdvancePrefix owner rest word ->
    R261AdvancePrefix owner (MoreTransitions edge rest) ((LAdvance owner, LIterTag) :: word)
