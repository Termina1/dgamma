module DGamma.L2R98ReachedNativeRemove

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine
import DGamma.L2R98NativeRemoveAt

%default total
%unbound_implicits off

||| Remove reaches the original packet's literal end: the constructor
||| only accepts the last original head followed by SlotScanEnd.
public export
data ReachedNativeRemove : (sn : DecEq Nat) -> (sk : DecEq Bool) -> (root : Nat) ->
  (moving, child : Component Bool (\_ => Unit) Unit String) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just ChildRemove) a} ->
  (0 spine : SlotScanSpine sn sk moving (Just ChildRemove) trail incoming) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) -> Type where
  NativeRemoveReached : {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
    {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
    {0 a, z, current : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 incoming : SlotInput sn (Just ChildRemove) a} ->
    (edge : Transition a z) -> (0 seen : PacketEdge ChildRemove edge) ->
    (0 scan : SlotScanFrame sn sk moving ChildRemove edge incoming) ->
    (next : SystemState Nat Bool (\_ => Unit) Unit String) ->
    (0 readback : NativeRemoveAt (fst (packetEdgeDictionaries edge)) (snd (packetEdgeDictionaries edge))
      root moving child a z current next) ->
    ReachedNativeRemove sn sk root moving child
      (SlotScanStep {input = incoming} edge seen scan (SlotScanEnd {input = frameForward scan})) current
