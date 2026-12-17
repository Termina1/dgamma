module DGamma.R254TakeNativePrefix

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.Metatheory
import Data.List

%default total
%unbound_implicits off

||| Take exactly the number of edges in the actual trace prefix.
public export
0 r254TakeNativePrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, last : SystemState name key value world error} ->
  (prior : Transitions first middle) -> (tail : Transitions middle last) ->
  take (transitionCount prior) (o19ActionWord (appendTransitions prior tail)) = o19ActionWord prior
r254TakeNativePrefix NoTransitions tail = Refl
r254TakeNativePrefix (MoreTransitions step rest) tail =
  cong (transitionAction step ::) (r254TakeNativePrefix rest tail)
