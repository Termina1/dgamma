module DGamma.L2R97ReachedNativeChild

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R90ChildRootFrame
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine

%default total
%unbound_implicits off

||| The original scanner's literal head and residual are still indexed by
||| the input spine. The runtime child is the component of that head.
public export
data ReachedNativeChild : (scanName : DecEq Nat) -> (scanKey : DecEq Bool) -> (root : Nat) ->
  (moving : Component Bool (\_ => Unit) Unit String) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  (0 spine : SlotScanSpine scanName scanKey moving (Just ChildBirth) trail BirthInput) ->
  (early : SystemState Nat Bool (\_ => Unit) Unit String) -> Type where
  NativeChildReached : {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
    {0 moving : Component Bool (\_ => Unit) Unit String} ->
    {0 a, b, z, early : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 rest : Transitions b z} ->
    {0 later : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) rest} ->
    (edge : Transition a b) -> (0 seen : PacketEdge ChildBirth edge) ->
    (0 scan : SlotScanFrame sn sk moving ChildBirth edge BirthInput) ->
    (tail : SlotScanSpine sn sk moving (Just OwnerBegin) later (frameForward scan)) ->
    (child : Component Bool (\_ => Unit) Unit String) -> (0 empty : EmptyChildPayload child) ->
    (0 label : transitionAction edge = OInsert 5 (ChildOf 2) child) ->
    (0 checkedOriginal : checkedApplyAction @{fst (packetEdgeDictionaries edge)} @{snd (packetEdgeDictionaries edge)}
      (OInsert 5 (ChildOf 2) child) a = Just (OInsertTag, b)) ->
    (0 resident : lookupFiber @{sn} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      5 (registry b) = Just (freshFiber child (ChildOf 2))) ->
    (reached : SystemState Nat Bool (\_ => Unit) Unit String) ->
    (0 checkedReached : checkedApplyAction @{fst (packetEdgeDictionaries edge)} @{snd (packetEdgeDictionaries edge)}
      (OInsert 5 (ChildOf 2) child) early = Just (OInsertTag, reached)) ->
    (0 frame : ChildRootFrame root moving (freshFiber child (ChildOf 2)) b reached) ->
    (0 valid : registryWellFormed @{fst (packetEdgeDictionaries edge)} @{snd (packetEdgeDictionaries edge)} reached = True) ->
    ReachedNativeChild sn sk root moving (SlotScanStep {input = BirthInput} edge seen scan tail) early
