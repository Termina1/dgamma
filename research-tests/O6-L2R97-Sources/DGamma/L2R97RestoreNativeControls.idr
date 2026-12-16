module DGamma.L2R97RestoreNativeControls

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R90ChildRootFrame
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine
import DGamma.L2R97NativeBeginAt
import DGamma.L2R97ReachedNativeBegin
import DGamma.L2R97ReachedNativeControls
import DGamma.L2R97ReachedNativeFinish
import DGamma.L2R97RestoreBeginHead
import DGamma.L2R97RestoreFinishHead

%default total
%unbound_implicits off

||| On a supplied, already-reached Child5 target, run Begin then Finish on
||| the exact returned successor, taking both original requests from the
||| same spine. Stop before Retire. The late absence, name exclusions and
||| incoming ordered frame/validity are not produced by this consumer.
export
restoreNativeControls : (0 previousName : DecEq Nat) -> (0 previousKey : DecEq Bool) ->
  {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
  {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just OwnerBegin) a} ->
  (spine : SlotScanSpine sn sk moving (Just OwnerBegin) trail incoming) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 notOwner : Not (root = 2)) -> (0 notChild : Not (root = 5)) ->
  (0 frame : ChildRootFrame root moving (freshFiber child (ChildOf 2)) a current) ->
  (0 valid : registryWellFormed @{previousName} @{previousKey} current = True) ->
  (0 absentLate : lookupFiber @{sn} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} root (registry z) = Nothing) ->
  ReachedNativeControls sn sk root moving child spine current
restoreNativeControls previousName previousKey {moving} {child} spine current notOwner notChild frame valid absentLate =
  case restoreBeginHead previousName previousKey {moving} {child} spine current notOwner frame valid of
    NativeBeginReached edge seen scan tail next begin =>
      NativeControlsReached edge seen scan tail next begin
        (restoreFinishHead (fst (packetEdgeDictionaries edge)) (snd (packetEdgeDictionaries edge))
          {moving} {child} tail next notOwner notChild begin absentLate)
