module DGamma.CP5L3R17LiveTail

import DGamma.Calculus
import DGamma.Coeffects
import Decidable.Equality

%default total
%unbound_implicits off

||| Consecutive actual target lookups after a starting cell. An absent
||| boundary cannot be skipped, even if the same raw name reappears later.
public export
data L3R17LiveTail :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> name ->
  {first, end : SystemState name key value world error} -> Transitions first end -> Type where
  L3R17LiveEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {selected : name} ->
    {state : SystemState name key value world error} ->
    L3R17LiveTail nameEq selected (the (Transitions state state) NoTransitions)
  L3R17LiveStep :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {selected : name} ->
    {first, middle, end : SystemState name key value world error} ->
    (edge : Transition first middle) -> (rest : Transitions middle end) ->
    (cell : Fiber name key value world error) ->
    (0 found : lookupFiber @{nameEq} selected (registry middle) = Just cell) ->
    L3R17LiveTail nameEq selected rest ->
    L3R17LiveTail nameEq selected (MoreTransitions edge rest)
