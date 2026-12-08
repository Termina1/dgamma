module DGamma.L2R32PhysicalCuts

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.Nat

%default total
%unbound_implicits off

||| Facts indexed by BOTH the edge and its real prefix. Two equal labels,
||| or even two equal edge values at distinct positions, are not a cursor.
public export
data NativeCutFacts : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, current, final : SystemState name key value world error} ->
  (fact : {before, after : SystemState name key value world error} ->
    Transitions initial before -> Transition before after -> Type) ->
  Transitions initial current -> Transitions current final -> Type where
  NativeCutEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, current : SystemState name key value world error} -> {past : Transitions initial current} ->
    {fact : {before, after : SystemState name key value world error} ->
      Transitions initial before -> Transition before after -> Type} ->
    NativeCutFacts fact past NoTransitions
  NativeCutStep : {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, current, middle, final : SystemState name key value world error} ->
    {fact : {before, after : SystemState name key value world error} ->
      Transitions initial before -> Transition before after -> Type} ->
    {past : Transitions initial current} -> {edge : Transition current middle} -> {tail : Transitions middle final} ->
    (0 here : fact past edge) ->
    NativeCutFacts fact (appendTransitions past (MoreTransitions edge NoTransitions)) tail ->
    NativeCutFacts fact past (MoreTransitions edge tail)

export
0 appendNoTransitionsRight : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> (run : Transitions first final) ->
  appendTransitions run NoTransitions = run
appendNoTransitionsRight NoTransitions = Refl
appendNoTransitionsRight (MoreTransitions edge rest) = cong (MoreTransitions edge) (appendNoTransitionsRight rest)
