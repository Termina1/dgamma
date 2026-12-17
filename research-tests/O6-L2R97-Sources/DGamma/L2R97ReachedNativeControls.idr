module DGamma.L2R97ReachedNativeControls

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
import DGamma.L2R97NativeBeginAt
import DGamma.L2R97ReachedNativeFinish

%default total
%unbound_implicits off

||| The two controls touch the same reached intermediate state. Finish is
||| indexed by the original Begin head's very residual and the opened row
||| from Begin, not by an independently supplied replay witness.
public export
data ReachedNativeControls : (sn : DecEq Nat) -> (sk : DecEq Bool) -> (root : Nat) ->
  (moving, child : Component Bool (\_ => Unit) Unit String) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just OwnerBegin) a} ->
  (0 spine : SlotScanSpine sn sk moving (Just OwnerBegin) trail incoming) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) -> Type where
  NativeControlsReached : {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
    {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
    {0 a, b, z, current : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 rest : Transitions b z} ->
    {0 later : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) rest} ->
    {0 incoming : SlotInput sn (Just OwnerBegin) a} ->
    (edge : Transition a b) -> (0 seen : PacketEdge OwnerBegin edge) ->
    (0 scan : SlotScanFrame sn sk moving OwnerBegin edge incoming) ->
    (tail : SlotScanSpine sn sk moving (Just OwnerFinish) later (frameForward scan)) ->
    (next : SystemState Nat Bool (\_ => Unit) Unit String) ->
    (0 begin : NativeBeginAt (fst (packetEdgeDictionaries edge)) (snd (packetEdgeDictionaries edge))
      root moving child a b current next) ->
    (finished : ReachedNativeFinish sn sk root moving child tail next (openedOwner begin)) ->
    ReachedNativeControls sn sk root moving child (SlotScanStep {input = incoming} edge seen scan tail) current
