module DGamma.R278ExactOccurrenceSplit

import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Split at the supplied physical occurrence of the very same edge.
||| Endpoint indices preserve the precise pre-state and post-state.
public export
0 r278ExactOccurrenceSplit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, before, afterState, last : SystemState name key value world error} ->
  (edge : Transition before afterState) -> (tape : Transitions first last) -> OccursIn edge tape ->
  (earlier : Transitions first before ** later : Transitions afterState last **
    appendTransitions earlier (MoreTransitions edge later) = tape)
r278ExactOccurrenceSplit edge (MoreTransitions _ rest) OccursHere = (NoTransitions ** rest ** Refl)
r278ExactOccurrenceSplit edge (MoreTransitions head rest) (OccursLater member) =
  case r278ExactOccurrenceSplit edge rest member of
    (earlier ** later ** exact) => (MoreTransitions head earlier ** later ** cong (MoreTransitions head) exact)
