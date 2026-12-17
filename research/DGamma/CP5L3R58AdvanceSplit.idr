module DGamma.CP5L3R58AdvanceSplit

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Move one literal physical head into the consumed prefix, retaining
||| the exact original tape and its occurrence coordinates.
public export
0 l3r58AdvanceSplit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, before, afterState, last : SystemState name key value world error} ->
  {whole : Transitions first last} ->
  (prior : Transitions first before) -> (hop : Transition before afterState) ->
  (remaining : Transitions afterState last) ->
  appendTransitions prior (MoreTransitions hop remaining) = whole ->
  appendTransitions (appendTransitions prior (MoreTransitions hop NoTransitions)) remaining = whole
l3r58AdvanceSplit prior hop remaining split =
  trans (appendTransitionsAssociative prior (MoreTransitions hop NoTransitions) remaining) split
