module DGamma.CP5L3R51OccursBeforeAppend

import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Membership in the first physical segment survives appending an exact
||| residual, without changing the dependent Fired edge in the witness.
public export
0 l3r51OccursBeforeAppend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {start, cut, endState, a, b : SystemState name key value world error} ->
  {edge : Transition a b} ->
  (prior : Transitions start cut) -> (later : Transitions cut endState) ->
  OccursIn edge prior -> OccursIn edge (appendTransitions prior later)
l3r51OccursBeforeAppend (MoreTransitions _ _) later OccursHere = OccursHere
l3r51OccursBeforeAppend (MoreTransitions _ rest) later (OccursLater inside) =
  OccursLater (l3r51OccursBeforeAppend rest later inside)
