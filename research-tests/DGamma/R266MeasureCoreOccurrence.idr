module DGamma.R266MeasureCoreOccurrence

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R266OccursOffset

%default total
%unbound_implicits off

||| Lift a particular core occurrence before an arbitrary right suffix.
||| The prefix in the result is made from the actual traversed cells.
public export
0 r266MeasureCoreOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, bound, final, before, next : SystemState name key value world error} ->
  (core : Transitions first bound) -> {edge : Transition before next} ->
  (occ : OccursIn edge core) -> (outside : Transitions bound final) ->
  R239MeasuredSite (transitionAction edge) (transitionTag edge) (r266OccursOffset occ) (appendTransitions core outside)
r266MeasureCoreOccurrence (MoreTransitions edge rest) OccursHere outside =
  MkR239MeasuredSite (MkLocatedActionOccurrence _ _ NoTransitions edge (appendTransitions rest outside) Refl Refl) Refl Refl
r266MeasureCoreOccurrence (MoreTransitions head rest) (OccursLater later) outside =
  case r266MeasureCoreOccurrence rest later outside of
    MkR239MeasuredSite (MkLocatedActionOccurrence b a front hit tail label split) measured rule =>
      MkR239MeasuredSite (MkLocatedActionOccurrence b a (MoreTransitions head front) hit tail label
        (cong (MoreTransitions head) split)) (cong S measured) rule
