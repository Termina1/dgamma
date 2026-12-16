module DGamma.CP5L3R51MeasuredPrefix

import DGamma.Calculus

%default total
%unbound_implicits off

||| An ordered physical tape segment with one classification per literal
||| edge (including its endpoints) and an exact physical width index.
public export
data L3R51MeasuredPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  ({a, b : SystemState name key value world error} -> Transition a b -> Type) ->
  {a, b : SystemState name key value world error} ->
  Transitions a b -> Nat -> Type where
  L3R51PrefixEnd :
    {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 classify : {a, b : SystemState name key value world error} -> Transition a b -> Type} ->
    {0 at : SystemState name key value world error} ->
    L3R51MeasuredPrefix classify (NoTransitions {state = at}) Z
  L3R51PrefixStep :
    {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 classify : {a, b : SystemState name key value world error} -> Transition a b -> Type} ->
    {0 a, middle, b : SystemState name key value world error} ->
    {0 edge : Transition a middle} -> {0 rest : Transitions middle b} ->
    {0 width : Nat} -> (0 role : classify edge) ->
    L3R51MeasuredPrefix classify rest width ->
    L3R51MeasuredPrefix classify (MoreTransitions edge rest) (S width)
