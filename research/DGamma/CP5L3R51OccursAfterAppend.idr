module DGamma.CP5L3R51OccursAfterAppend

import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Membership in the second physical segment shifts once per actual prior
||| transition, not by comparing raw labels or endpoints.
public export
0 l3r51OccursAfterAppend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {start, cut, endState, a, b : SystemState name key value world error} ->
  {edge : Transition a b} ->
  (prior : Transitions start cut) -> (later : Transitions cut endState) ->
  OccursIn edge later -> OccursIn edge (appendTransitions prior later)
l3r51OccursAfterAppend NoTransitions _ inside = inside
l3r51OccursAfterAppend (MoreTransitions _ rest) later inside =
  OccursLater (l3r51OccursAfterAppend rest later inside)
