module DGamma.CP5L3R29RemoveTail

import DGamma.Calculus

%default total
%unbound_implicits off

||| Only actual O-Remove edges, with no restriction on the removed names.
public export
data L3R29RemoveTail :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  Transitions first end -> Type where
  L3R29RemoveEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {state : SystemState name key value world error} ->
    L3R29RemoveTail (the (Transitions state state) NoTransitions)
  L3R29RemoveNext :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {before, middle, end : SystemState name key value world error} ->
    (edge : Transition before middle) -> (tail : Transitions middle end) ->
    (removed : name) -> (0 isRemove : transitionAction edge = ORemove removed) ->
    L3R29RemoveTail tail -> L3R29RemoveTail (MoreTransitions edge tail)
