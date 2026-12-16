module DGamma.L2R95OwnerAtPacketEnd

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine
import DGamma.L2R95SlotFinishOwner
import DGamma.L2R95OwnerSurvivesChildTail

%default total
%unbound_implicits off

||| The Begin-to-Finish payload in the same original spine leads to a
||| resident Owner2 at its last state. No insertion uniqueness is needed.
export
0 ownerAtPacketEnd : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (moving : Component Bool (\_ => Unit) Unit String) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  (0 spine : SlotScanSpine ne ke moving (Just ChildBirth) trail BirthInput) ->
  (row : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{ne} 2 (registry z) = Just row)
ownerAtPacketEnd ne ke moving (SlotScanStep _ _ _
    (SlotScanStep _ _ beginFrame (SlotScanStep finish seen _ childTail))) =
  case slotFinishOwner ne finish seen (frameForward beginFrame) of
    (row ** found) => (row ** ownerSurvivesChildTail ne ke moving childTail row found)
