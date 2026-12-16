module DGamma.L2R98RestoreNativeLifecycleTail

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R90ChildRootFrame
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine
import DGamma.L2R97NativeFinishAt
import DGamma.L2R98NativeRetireAt
import DGamma.L2R98ReachedNativeLifecycleTail
import DGamma.L2R98ReachedNativeRetire
import DGamma.L2R98RestoreRemoveHead
import DGamma.L2R98RestoreRetireHead

%default total
%unbound_implicits off

||| Take the supplied Finish target to the observed Retire successor,
||| then consume its own returned Remove tail once, at that successor.
export
restoreNativeLifecycleTail : (0 finishName : DecEq Nat) -> (0 finishKey : DecEq Bool) ->
  {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
  {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
  {0 start, beforeFinish, a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just ChildRetire) a} ->
  {0 owner : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (spine : SlotScanSpine sn sk moving (Just ChildRetire) trail incoming) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 finish : NativeFinishAt finishName finishKey root moving child start a beforeFinish current owner) ->
  ReachedNativeLifecycleTail sn sk root moving child spine current
restoreNativeLifecycleTail finishName finishKey {moving} {child} spine current finish =
  case restoreRetireHead finishName finishKey {moving} {child} spine current finish of
    NativeRetireReached edge seen scan tail next retired =>
      NativeLifecycleTailReached edge seen scan tail next retired
        (restoreRemoveHead (fst (packetEdgeDictionaries edge)) (snd (packetEdgeDictionaries edge)) {moving} {child} tail next retired)
