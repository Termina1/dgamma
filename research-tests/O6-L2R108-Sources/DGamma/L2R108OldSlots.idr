module DGamma.L2R108OldSlots

import Data.List
import DGamma.L2R93PacketSlot

%default total
%unbound_implicits off

||| Fixed five slots of the old packet; not a scheduler or open grammar.
public export
oldSlots : List PacketSlot
oldSlots = [ChildBirth, OwnerBegin, OwnerFinish, ChildRetire, ChildRemove]
