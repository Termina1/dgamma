module DGamma.L2R92OriginalPacketPermissions

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PacketStates
import DGamma.L2R72PhysicalCut
import DGamma.L2R85CheckedInsertGuards
import DGamma.L2R92BackwardPacketPermissions
import DGamma.L2R92PacketProvisionPermissions

%default total
%unbound_implicits off

||| All six original-state permissions are licensed by the actual late
||| Root. Neither its freshness nor any relocated result is used here.
export
0 originalPacketPermissions :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  PacketProvisionPermissions (packetStates (cutState cut) (oldBorn old) (oldOpened old) (oldFinished old)
    (oldRetired old) (actionBeforeState birth)) comp
originalPacketPermissions {root} {comp} birth cut old =
  backwardPacketPermissions (packetStates (cutState cut) (oldBorn old) (oldOpened old) (oldFinished old)
    (oldRetired old) (actionBeforeState birth)) (originalPacket old) comp
    (snd (checkedInsertGuards (fst fixtureDictionaries) (snd fixtureDictionaries) root Root comp
      (actionBeforeState birth) (actionAfterState birth) (checkedLateRoot old)))
