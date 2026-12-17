module DGamma.R254FilterWholeTrace

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.Metatheory
import Data.List

%default total
%unbound_implicits off

||| A label policy approved on every actual trace edge preserves its word.
public export
0 r254FilterWholeTrace :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ok : Action name key value world error -> Bool) ->
  {first, last : SystemState name key value world error} -> (trace : Transitions first last) ->
  ({before, afterState : SystemState name key value world error} ->
    (step : Transition before afterState) -> OccursIn step trace -> ok (transitionAction step) = True) ->
  filter ok (o19ActionWord trace) = o19ActionWord trace
r254FilterWholeTrace ok NoTransitions approve = Refl
r254FilterWholeTrace ok (MoreTransitions step rest) approve = rewrite approve step OccursHere in
  cong (transitionAction step ::) (r254FilterWholeTrace ok rest (\edge, hit => approve edge (OccursLater hit)))
