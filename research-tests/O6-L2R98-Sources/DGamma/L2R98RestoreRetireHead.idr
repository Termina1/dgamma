module DGamma.L2R98RestoreRetireHead

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.CP4RuntimeBindings
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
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
import DGamma.L2R97NativeFinishAt
import DGamma.L2R98NativeRetireAt
import DGamma.L2R98ReachedNativeRetire
import DGamma.L2R98RunNativeRetireAt

%default total
%unbound_implicits off

||| Take the checked Retire from the literal recognized head. The replay
||| source is the Finish target; its ordered frame and validity are
||| supplied by that very reached Finish readback.
export
restoreRetireHead : (0 finishName : DecEq Nat) -> (0 finishKey : DecEq Bool) ->
  {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
  {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
  {0 start, beforeFinish, a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just ChildRetire) a} ->
  {0 owner : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (spine : SlotScanSpine sn sk moving (Just ChildRetire) trail incoming) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 finish : NativeFinishAt finishName finishKey root moving child start a beforeFinish current owner) ->
  ReachedNativeRetire sn sk root moving child spine current
restoreRetireHead finishName finishKey {moving} {child} {a} {incoming}
    (SlotScanStep {b} (Fired ne ke op tag checked) seen scan tail) current finish =
  case runNativeRetireAt finishName finishKey ne ke {moving} {row = freshFiber child (ChildOf 2)} a b current
      (finishSuccessorFrame finish) (finishTargetValid finish)
      (original (Fired {before = a} {afterState = b} ne ke op tag checked) seen) of
    Element next readback => NativeRetireReached (Fired {before = a} {afterState = b} ne ke op tag checked) seen scan tail next readback
  where
    0 original : (0 edge : Transition a b) -> (0 seen : PacketEdge ChildRetire edge) ->
      checkedApplyAction @{fst (packetEdgeDictionaries edge)} @{snd (packetEdgeDictionaries edge)} (ORetire 5) a = Just (ORetireTag, b)
    original (Fired _ _ _ _ checked) seen = case seen of
      SeenPacketEdge form _ rightTag => case form of RetireForm => case rightTag of Refl => checked
