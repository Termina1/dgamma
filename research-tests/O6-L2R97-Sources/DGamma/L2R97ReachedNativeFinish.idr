module DGamma.L2R97ReachedNativeFinish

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
import DGamma.L2R97NativeFinishAt

%default total
%unbound_implicits off

||| The precise recognized Finish head and still-unreplayed Retire suffix,
||| with the exact opened row inherited from Begin and the observed Finish
||| target, plan, callback readback and ordered frame.
public export
data ReachedNativeFinish : (sn : DecEq Nat) -> (sk : DecEq Bool) -> (root : Nat) ->
  (moving, child : Component Bool (\_ => Unit) Unit String) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just OwnerFinish) a} ->
  (0 spine : SlotScanSpine sn sk moving (Just OwnerFinish) trail incoming) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 owner : Fiber Nat Bool (\_ => Unit) Unit String) -> Type where
  NativeFinishReached : {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
    {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
    {0 a, b, z, current : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 rest : Transitions b z} ->
    {0 later : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) rest} ->
    {0 incoming : SlotInput sn (Just OwnerFinish) a} -> {0 owner : Fiber Nat Bool (\_ => Unit) Unit String} ->
    (edge : Transition a b) -> (0 seen : PacketEdge OwnerFinish edge) ->
    (0 scan : SlotScanFrame sn sk moving OwnerFinish edge incoming) ->
    (tail : SlotScanSpine sn sk moving (Just ChildRetire) later (frameForward scan)) ->
    (next : SystemState Nat Bool (\_ => Unit) Unit String) ->
    (0 readback : NativeFinishAt (fst (packetEdgeDictionaries edge)) (snd (packetEdgeDictionaries edge))
      root moving child a b current next owner) ->
    ReachedNativeFinish sn sk root moving child (SlotScanStep {input = incoming} edge seen scan tail) current owner
