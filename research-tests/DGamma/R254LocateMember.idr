module DGamma.R254LocateMember

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Reify a physical member at the actual position witnessed by its path.
||| No value-based search and no equality decision on transitions.
public export
0 r254LocateMember :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, before, afterState : SystemState name key value world error} ->
  (trace : Transitions first last) -> (step : Transition before afterState) -> OccursIn step trace ->
  LocatedActionOccurrence (transitionAction step) trace
r254LocateMember (MoreTransitions step rest) _ OccursHere = MkLocatedActionOccurrence _ _ NoTransitions step rest Refl Refl
r254LocateMember (MoreTransitions head rest) step (OccursLater hit) = case r254LocateMember rest step hit of
  MkLocatedActionOccurrence source target earlier found later exact split =>
    MkLocatedActionOccurrence source target (MoreTransitions head earlier) found later exact (cong (MoreTransitions head) split)
