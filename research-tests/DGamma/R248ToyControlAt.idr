module DGamma.R248ToyControlAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R220BATrajectory
import DGamma.R248NativeControlPhase
import DGamma.R248ToyAtReadback
import DGamma.R248ToyControlRead
import Data.Fin
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the inexpensive native payload is decided at the finite slot.
||| The public tag equality and physical control phase are then derived.
public export
0 r248ToyControlAt :
  {initial, end : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  (tape : Transitions initial end) ->
  AlignedTransitions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) tape ->
  (slot : Fin (transitionCount tape)) -> (selected : Nat) ->
  (action : Action Nat ToyKey ToyValue ToyRuntime String) -> (control : O19LocalControl selected action) ->
  (tag : RuleTag) -> r220ProjectedEdge tape slot = (action, tag) ->
  R248ToyControlRead tape (finToNat slot) selected control tag
r248ToyControlAt tape aligned slot selected action control tag exact =
  case r248ToyAtReadback tape slot action tag exact of
    (hit ** (coordinate, nativeTag, scannerTag)) =>
      case r248NativeControlPhase (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) aligned selected control hit of
        (row ** (found, phase)) => (hit ** row ** (coordinate, nativeTag, scannerTag, found, phase))
