module DGamma.L2R98RestoreRemoveHead

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R90ChildRootFrame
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
import DGamma.L2R98NativeRemoveAt
import DGamma.L2R98NativeRetireAt
import DGamma.L2R98ReachedNativeRemove
import DGamma.L2R98RootOnlyFrame
import DGamma.L2R98RunNativeRemoveAt

%default total
%unbound_implicits off

||| Use the literal original last edge at the observed Retire successor.
||| The forwarded SlotScanEnd identifies the source packet's endpoint.
export
restoreRemoveHead : (0 retireName : DecEq Nat) -> (0 retireKey : DecEq Bool) ->
  {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
  {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
  {0 start, beforeRetire, a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just ChildRemove) a} ->
  (spine : SlotScanSpine sn sk moving (Just ChildRemove) trail incoming) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 retired : NativeRetireAt retireName retireKey root moving (freshFiber child (ChildOf 2)) start a beforeRetire current) ->
  ReachedNativeRemove sn sk root moving child spine current
restoreRemoveHead retireName retireKey {moving} {child} {a} {z}
    (SlotScanStep (Fired ne ke op tag checked) seen scan SlotScanEnd) current retired =
  case runNativeRemoveAt retireName retireKey ne ke {moving} {child} a z current
      (retireSuccessorFrame retired) (retireTargetValid retired)
      (original (Fired {before = a} {afterState = z} ne ke op tag checked) seen) of
    Element next readback => NativeRemoveReached (Fired {before = a} {afterState = z} ne ke op tag checked) seen scan next readback
  where
    0 original : (0 edge : Transition a z) -> (0 seen : PacketEdge ChildRemove edge) ->
      checkedApplyAction @{fst (packetEdgeDictionaries edge)} @{snd (packetEdgeDictionaries edge)} (ORemove 5) a = Just (ORemoveTag, z)
    original (Fired _ _ _ _ checked) seen = case seen of
      SeenPacketEdge form _ rightTag => case form of RemoveForm => case rightTag of Refl => checked
