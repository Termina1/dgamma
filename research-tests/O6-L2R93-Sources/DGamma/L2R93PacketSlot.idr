module DGamma.L2R93PacketSlot

%default total
%unbound_implicits off

||| The five ordered slots of the old crossing (not the late Root).
public export
data PacketSlot = ChildBirth | OwnerBegin | OwnerFinish | ChildRetire | ChildRemove
