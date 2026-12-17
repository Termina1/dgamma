module DGamma.R271HeadAtSlot

import DGamma.Calculus
import DGamma.CP3
import DGamma.R266SameOccurrenceCut

%default total
%unbound_implicits off

||| Identify the pre-state of a mapped global hit with the reached
||| native head at that slot. No equation between raw request labels is
||| needed to identify the cut, and no source-state lookup is borrowed.
public export
0 r271HeadAtSlot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, start, next, end, final : SystemState name key value world error} -> {target : Transitions initial final} ->
  (front : Transitions initial start) -> (edge : Transition start next) -> (rest : Transitions next end) ->
  (outside : Transitions end final) ->
  appendTransitions front (appendTransitions (MoreTransitions edge rest) outside) = target ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action target) ->
  locatedActionOrdinal hit = transitionCount front -> actionBeforeState hit = start
r271HeadAtSlot {start} {next} front edge rest outside split hit slot =
  r266SameOccurrenceCut hit (MkLocatedActionOccurrence start next front edge (appendTransitions rest outside) Refl split) slot
