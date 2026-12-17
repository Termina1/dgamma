module DGamma.R253SegmentOccurrence

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Lift a located cell through its actual enclosing append equation.
||| Both extensions use the same transitions and dependent states.
public export
0 r253SegmentOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, first, last, final : SystemState name key value world error} ->
  (leading : Transitions initial first) -> (segment : Transitions first last) ->
  (trailing : Transitions last final) -> {whole : Transitions initial final} ->
  appendTransitions leading (appendTransitions segment trailing) = whole ->
  {action : Action name key value world error} ->
  LocatedActionOccurrence action segment -> LocatedActionOccurrence action whole
r253SegmentOccurrence leading segment trailing exact
    (MkLocatedActionOccurrence before afterState earlier edge later labelled split) =
  MkLocatedActionOccurrence before afterState (appendTransitions leading earlier) edge
    (appendTransitions later trailing) labelled
    (trans (appendTransitionsAssociative leading earlier (MoreTransitions edge (appendTransitions later trailing)))
      (trans (cong (appendTransitions leading) (sym (appendTransitionsAssociative earlier (MoreTransitions edge later) trailing)))
        (trans (cong (\part => appendTransitions leading (appendTransitions part trailing)) split) exact)))
