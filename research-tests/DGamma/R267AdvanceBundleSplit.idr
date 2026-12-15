module DGamma.R267AdvanceBundleSplit

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Advance a literal source bundle cursor through one genuine edge,
||| without changing the enclosing source tape or the outside suffix.
public export
0 r267AdvanceBundleSplit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, start, next, end, final : SystemState name key value world error} ->
  (front : Transitions initial start) -> (edge : Transition start next) ->
  (rest : Transitions next end) -> (outside : Transitions end final) ->
  {whole : Transitions initial final} ->
  appendTransitions front (appendTransitions (MoreTransitions edge rest) outside) = whole ->
  appendTransitions (appendTransitions front (MoreTransitions edge NoTransitions)) (appendTransitions rest outside) = whole
r267AdvanceBundleSplit front edge rest outside split =
  trans (appendTransitionsAssociative front (MoreTransitions edge NoTransitions) (appendTransitions rest outside)) split
