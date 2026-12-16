module DGamma.L2R109RequestedTape

import Data.List
import DGamma.Calculus

%default total
%unbound_implicits off

||| Native edges read alongside their exact requests. Indexing the word
||| makes the known five/six-cell shape available without a second run.
public export
data RequestedTape : {name, key, world, error : Type} -> {0 value : key -> Type} ->
  {0 a, z : SystemState name key value world error} ->
  (0 run : Transitions a z) -> List (Action name key value world error, RuleTag) -> Type where
  RequestsEnd : {name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 a : SystemState name key value world error} -> RequestedTape (NoTransitions {state = a}) []
  RequestsStep : {name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 a, b, z : SystemState name key value world error} ->
    (edge : Transition a b) -> {0 tail : Transitions b z} ->
    {0 op : Action name key value world error} -> {0 tag : RuleTag} ->
    {0 word : List (Action name key value world error, RuleTag)} ->
    (0 label : transitionAction edge = op) -> (0 rule : transitionTag edge = tag) ->
    RequestedTape tail word -> RequestedTape (MoreTransitions edge tail) ((op, tag) :: word)
