module DGamma.R255RawReadFromWord

import DGamma.Calculus
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5RawClosingRankSpike
import Data.List

%default total
%unbound_implicits off

||| Read at any ordinal of an actual tape via its observation word. The
||| equation also accounts for out-of-range reads and relates no states.
public export
0 r255RawReadFromWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} ->
  (trace : Transitions initial final) -> (ordinal : Nat) ->
  rawClosingActionAt name key world error value ordinal trace = head' (drop ordinal (o19ActionWord trace))
r255RawReadFromWord NoTransitions Z = Refl
r255RawReadFromWord NoTransitions (S _) = Refl
r255RawReadFromWord (MoreTransitions (Fired nameEq keyEq action tag checked) rest) Z = Refl
r255RawReadFromWord (MoreTransitions step rest) (S ordinal) = r255RawReadFromWord rest ordinal
