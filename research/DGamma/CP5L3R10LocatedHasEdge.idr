module DGamma.CP5L3R10LocatedHasEdge

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Forget the split of a located action while retaining the actual edge
||| occurrence required by effect generators.
public export
0 l3r10LocatedHasEdge :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {tape : Transitions first end} ->
  {action : Action name key value world error} -> (located : LocatedActionOccurrence action tape) ->
  OccursIn (locatedTransition located) tape
l3r10LocatedHasEdge {name} {key} {world} {error} {value} {tape} located =
  replace {p = OccursIn (locatedTransition located)} (actionOccurrenceDecomposition located)
    (embed (beforeActionOccurrence located) (locatedTransition located) (afterActionOccurrence located))
  where
    0 embed : {initial, source, target, finalState : SystemState name key value world error} ->
      (earlier : Transitions initial source) -> (event : Transition source target) ->
      (later : Transitions target finalState) -> OccursIn event (appendTransitions earlier (MoreTransitions event later))
    embed NoTransitions event later = OccursHere
    embed (MoreTransitions head rest) event later = OccursLater (embed rest event later)
