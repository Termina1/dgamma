module DGamma.R242NativeWord

import DGamma.Calculus
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R222SerialCheckedReplay
import Decidable.Equality

%default total
%unbound_implicits off

||| Relate the producer's action observation to the exact executable
||| request extractor, on the same physical tape and in order.
public export
0 r242NativeWordObservation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} ->
  (trace : Transitions first final) -> o19ActionWord trace = macroNativeWord trace
r242NativeWordObservation NoTransitions = Refl
r242NativeWordObservation (MoreTransitions (Fired _ _ action _ _) rest) =
  cong (action ::) (r242NativeWordObservation rest)
