module DGamma.R246ContinuationWidth

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R222SerialCheckedReplay
import DGamma.R242NativeWord
import DGamma.R246ReachedContinuation
import Data.List

%default total
%unbound_implicits off

||| Read the physical width of the exact native continuation. Equality of
||| request words gives this bound, but not equality of endpoints or of
||| dependent transition objects.
public export
0 r246ContinuationWidth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final, oldStart, oldEnd : SystemState name key value world error} ->
  {reached : Transitions initial final} -> {start : Nat} ->
  (old : Transitions oldStart oldEnd) ->
  (continuation : R246ReachedContinuation name key world error value reached start (macroNativeWord old)) ->
  transitionCount (continuationTape continuation) = transitionCount old
r246ContinuationWidth old continuation =
  trans (sym (o19ActionWordLength (continuationTape continuation)))
    (trans (cong length (r242NativeWordObservation (continuationTape continuation)))
      (trans (cong length (continuationWord continuation))
        (trans (sym (cong length (r242NativeWordObservation old))) (o19ActionWordLength old))))
