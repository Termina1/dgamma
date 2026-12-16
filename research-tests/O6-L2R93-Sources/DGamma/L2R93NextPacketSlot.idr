module DGamma.L2R93NextPacketSlot

import Data.Maybe
import DGamma.L2R93PacketSlot

%default total
%unbound_implicits off

public export
nextPacketSlot : PacketSlot -> Maybe PacketSlot
nextPacketSlot ChildBirth = Just OwnerBegin
nextPacketSlot OwnerBegin = Just OwnerFinish
nextPacketSlot OwnerFinish = Just ChildRetire
nextPacketSlot ChildRetire = Just ChildRemove
nextPacketSlot ChildRemove = Nothing
