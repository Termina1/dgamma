module DGamma.R271AdvanceImageSplit

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Advance a native target split by the actual head edge, not its label.
public export
0 r271AdvanceImageSplit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, start, next, end, final : SystemState name key value world error} -> {target : Transitions initial final} ->
  (front : Transitions initial start) -> (edge : Transition start next) -> (rest : Transitions next end) ->
  (outside : Transitions end final) ->
  appendTransitions front (appendTransitions (MoreTransitions edge rest) outside) = target ->
  appendTransitions (appendTransitions front (MoreTransitions edge NoTransitions)) (appendTransitions rest outside) = target
r271AdvanceImageSplit front edge rest outside split =
  trans (appendTransitionsAssociative front (MoreTransitions edge NoTransitions) (appendTransitions rest outside)) split
