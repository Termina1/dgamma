module DGamma.L2R93PacketActionForm

import DGamma.Calculus
import DGamma.L2R93PacketSlot

%default total
%unbound_implicits off

||| Action kind and names, before inspecting any component payload.
public export
data PacketActionForm : PacketSlot -> Action Nat Bool (\_ => Unit) Unit String -> Type where
  ChildForm : {comp : Component Bool (\_ => Unit) Unit String} ->
    PacketActionForm ChildBirth (OInsert 5 (ChildOf 2) comp)
  BeginForm : PacketActionForm OwnerBegin (LBegin 2)
  FinishForm : PacketActionForm OwnerFinish (LAdvance 2)
  RetireForm : PacketActionForm ChildRetire (ORetire 5)
  RemoveForm : PacketActionForm ChildRemove (ORemove 5)
