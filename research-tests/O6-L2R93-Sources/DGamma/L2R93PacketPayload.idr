module DGamma.L2R93PacketPayload

import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketActionForm
import DGamma.L2R93EmptyChildPayload

%default total
%unbound_implicits off

public export
PacketPayload : {slot : PacketSlot} -> {action : Action Nat Bool (\_ => Unit) Unit String} ->
  PacketActionForm slot action -> Type
PacketPayload (ChildForm {comp}) = EmptyChildPayload comp
PacketPayload BeginForm = ()
PacketPayload FinishForm = ()
PacketPayload RetireForm = ()
PacketPayload RemoveForm = ()
