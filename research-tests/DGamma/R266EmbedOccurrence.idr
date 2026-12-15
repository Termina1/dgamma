module DGamma.R266EmbedOccurrence

import DGamma.Calculus
import DGamma.CP3
import DGamma.R236NativeTape

%default total
%unbound_implicits off

||| Lift this exact occurrence through a literal dependent split. Retain
||| its pre-state, so source-release lookup is tied to the physical cell.
public export
0 r266EmbedOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, first, last, final : SystemState name key value world error} ->
  (whole : Transitions initial final) -> (front : Transitions initial first) ->
  (segment : Transitions first last) -> (outside : Transitions last final) ->
  appendTransitions front (appendTransitions segment outside) = whole ->
  {request : Action name key value world error} -> (local : LocatedActionOccurrence request segment) ->
  (hit : LocatedActionOccurrence request whole **
    (actionBeforeState hit = actionBeforeState local,
     locatedActionOrdinal hit = transitionCount front + locatedActionOrdinal local,
     transitionTag (locatedTransition hit) = transitionTag (locatedTransition local)))
r266EmbedOccurrence whole front segment outside exact (MkLocatedActionOccurrence b a prior edge rest label split) =
  (MkLocatedActionOccurrence b a (appendTransitions front prior) edge (appendTransitions rest outside) label
    (trans (appendTransitionsAssociative front prior (MoreTransitions edge (appendTransitions rest outside)))
      (trans (cong (appendTransitions front)
        (trans (sym (appendTransitionsAssociative prior (MoreTransitions edge rest) outside))
          (cong (\native => appendTransitions native outside) split))) exact)) **
    (Refl, r236NativeAppendCount front prior, Refl))
