module DGamma.R254NativeWordMember

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.Metatheory
import Data.List.Elem

%default total
%unbound_implicits off

||| Forget the states of an authentic member only to classify its label.
public export
0 r254NativeWordMember :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, before, afterState : SystemState name key value world error} ->
  (trace : Transitions first last) -> (step : Transition before afterState) -> OccursIn step trace ->
  Elem (transitionAction step) (o19ActionWord trace)
r254NativeWordMember (MoreTransitions step rest) _ OccursHere = Here
r254NativeWordMember (MoreTransitions head rest) step (OccursLater hit) = There (r254NativeWordMember rest step hit)
