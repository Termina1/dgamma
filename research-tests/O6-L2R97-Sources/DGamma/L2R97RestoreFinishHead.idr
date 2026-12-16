module DGamma.L2R97RestoreFinishHead

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketActionForm
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R93PacketPayload
import DGamma.L2R93PacketSlot
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine
import DGamma.L2R95BackwardNativeAbsence
import DGamma.L2R95NativeLookupObservation
import DGamma.L2R97NativeBeginAt
import DGamma.L2R97NativeFinishAt
import DGamma.L2R97ReachedNativeFinish
import DGamma.L2R97RunNativeFinishAt

%default total
%unbound_implicits off

||| Trial the real recognized Finish head at the actual Begin endpoint.
||| Pull the late Root's absence back over the unchanged original residual,
||| then make the one reached trial using the original Finish decisions.
export
restoreFinishHead : (0 beginName : DecEq Nat) -> (0 beginKey : DecEq Bool) ->
  {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
  {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
  {0 start, beforeBegin, a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just OwnerFinish) a} ->
  (spine : SlotScanSpine sn sk moving (Just OwnerFinish) trail incoming) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 notOwner : Not (root = 2)) -> (0 notChild : Not (root = 5)) ->
  (0 begin : NativeBeginAt beginName beginKey root moving child start a beforeBegin current) ->
  (0 absentLate : lookupFiber @{sn} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} root (registry z) = Nothing) ->
  ReachedNativeFinish sn sk root moving child spine current (openedOwner begin)
restoreFinishHead beginName beginKey {sn} {sk} {root} {moving} {child} {a} {incoming}
    (SlotScanStep {b} (Fired ne ke op tag checked) seen scan tail) current notOwner notChild begin absentLate =
  case runNativeFinishAt beginName beginKey ne ke {moving} {child} a b current notOwner notChild begin
      (original (Fired {before = a} {afterState = b} ne ke op tag checked) seen)
      (trans (nativeLookupObservation ne sn root a)
        (backwardNativeAbsence sn sk moving root notOwner notChild
          (SlotScanStep {input = incoming} (Fired {before = a} {afterState = b} ne ke op tag checked) seen scan tail) absentLate)) of
    Element next readback => NativeFinishReached (Fired {before = a} {afterState = b} ne ke op tag checked) seen scan tail next readback
  where
    0 original : (0 edge : Transition a b) -> (0 seen : PacketEdge OwnerFinish edge) ->
      checkedApplyAction @{fst (packetEdgeDictionaries edge)} @{snd (packetEdgeDictionaries edge)} (LAdvance 2) a = Just (LFinishTag, b)
    original (Fired _ _ _ _ checked) seen = case seen of
      SeenPacketEdge form _ rightTag => case form of FinishForm => case rightTag of Refl => checked
