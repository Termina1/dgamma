module DGamma.L2R97RestoreBeginHead

import Data.DPair
import Data.Maybe
import Decidable.Equality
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
import DGamma.L2R97NativeBeginAt
import DGamma.L2R97ReachedNativeBegin
import DGamma.L2R97RunNativeBeginAt

%default total
%unbound_implicits off

||| Take Begin from the literal recognized head, run that request at the
||| framed source and retain this very head's forwarded Finish suffix.
export
restoreBeginHead : (0 previousName : DecEq Nat) -> (0 previousKey : DecEq Bool) ->
  {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
  {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just OwnerBegin) a} ->
  (spine : SlotScanSpine sn sk moving (Just OwnerBegin) trail incoming) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 notOwner : Not (root = 2)) -> (0 frame : ChildRootFrame root moving (freshFiber child (ChildOf 2)) a current) ->
  (0 valid : registryWellFormed @{previousName} @{previousKey} current = True) ->
  ReachedNativeBegin sn sk root moving child spine current
restoreBeginHead previousName previousKey {a} {moving} {child} (SlotScanStep {b} (Fired ne ke op tag checked) seen scan tail)
    current notOwner frame valid =
  case runNativeBeginAt previousName previousKey ne ke {moving} {child} a b current notOwner
      (original (Fired {before = a} {afterState = b} ne ke op tag checked) seen) frame valid of
    Element next readback => NativeBeginReached (Fired {before = a} {afterState = b} ne ke op tag checked) seen scan tail next readback
  where
    0 original : (0 edge : Transition a b) -> (0 seen : PacketEdge OwnerBegin edge) ->
      checkedApplyAction @{fst (packetEdgeDictionaries edge)} @{snd (packetEdgeDictionaries edge)} (LBegin 2) a = Just (LBeginTag, b)
    original (Fired _ _ _ _ checked) seen = case seen of
      SeenPacketEdge form _ rightTag => case form of BeginForm => case rightTag of Refl => checked
