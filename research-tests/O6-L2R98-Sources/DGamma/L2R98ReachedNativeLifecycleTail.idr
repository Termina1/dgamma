module DGamma.L2R98ReachedNativeLifecycleTail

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
import DGamma.L2R98NativeRetireAt
import DGamma.L2R98ReachedNativeRemove

%default total
%unbound_implicits off

||| The two lifecycle trials share this Retire's actual target. Remove
||| consumes the same Retire head's literal original forwarded tail.
public export
data ReachedNativeLifecycleTail : (sn : DecEq Nat) -> (sk : DecEq Bool) -> (root : Nat) ->
  (moving, child : Component Bool (\_ => Unit) Unit String) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just ChildRetire) a} ->
  (0 spine : SlotScanSpine sn sk moving (Just ChildRetire) trail incoming) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) -> Type where
  NativeLifecycleTailReached : {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
    {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
    {0 a, b, z, current : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 rest : Transitions b z} ->
    {0 later : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) rest} ->
    {0 incoming : SlotInput sn (Just ChildRetire) a} ->
    (edge : Transition a b) -> (0 seen : PacketEdge ChildRetire edge) ->
    (0 scan : SlotScanFrame sn sk moving ChildRetire edge incoming) ->
    (tail : SlotScanSpine sn sk moving (Just ChildRemove) later (frameForward scan)) ->
    (next : SystemState Nat Bool (\_ => Unit) Unit String) ->
    (0 retire : NativeRetireAt (fst (packetEdgeDictionaries edge)) (snd (packetEdgeDictionaries edge))
      root moving (freshFiber child (ChildOf 2)) a b current next) ->
    (removed : ReachedNativeRemove sn sk root moving child tail next) ->
    ReachedNativeLifecycleTail sn sk root moving child (SlotScanStep {input = incoming} edge seen scan tail) current
