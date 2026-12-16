module DGamma.L2R93PacketExpectedTag

import DGamma.Calculus
import DGamma.L2R93PacketSlot

%default total
%unbound_implicits off

public export
packetExpectedTag : PacketSlot -> RuleTag
packetExpectedTag ChildBirth = OInsertTag
packetExpectedTag OwnerBegin = LBeginTag
packetExpectedTag OwnerFinish = LFinishTag
packetExpectedTag ChildRetire = ORetireTag
packetExpectedTag ChildRemove = ORemoveTag
