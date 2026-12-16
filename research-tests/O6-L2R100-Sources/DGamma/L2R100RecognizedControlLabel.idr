module DGamma.L2R100RecognizedControlLabel

import DGamma.Calculus
import DGamma.L2R93PacketActionForm
import DGamma.L2R93PacketSlot

%default total
%unbound_implicits off

||| The control label is read from the literal original slot evidence.
||| Child payload is deliberately not identified by this projection.
export
0 recognizedControlLabel : {0 action : Action Nat Bool (\_ => Unit) Unit String} -> {0 slot : PacketSlot} ->
  PacketActionForm slot action ->
  action = (case slot of
    ChildBirth => action
    OwnerBegin => LBegin 2
    OwnerFinish => LAdvance 2
    ChildRetire => ORetire 5
    ChildRemove => ORemove 5)
recognizedControlLabel ChildForm = Refl
recognizedControlLabel BeginForm = Refl
recognizedControlLabel FinishForm = Refl
recognizedControlLabel RetireForm = Refl
recognizedControlLabel RemoveForm = Refl
