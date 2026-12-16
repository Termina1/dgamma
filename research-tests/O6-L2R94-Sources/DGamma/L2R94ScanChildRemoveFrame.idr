module DGamma.L2R94ScanChildRemoveFrame

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R76ResidentDecisionFrame
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketActionForm
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R93PacketPayload
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdge
import DGamma.L2R93NativeChildRemovePermission
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame

%default total
%unbound_implicits off

||| Classify Remove via the reached retired child; pull permission back
||| over the deletion certified by this original edge.
export
0 scanChildRemoveFrame : (scanName : DecEq Nat) -> (scanKey : DecEq Bool) ->
  (moving : Component Bool (\_ => Unit) Unit String) -> {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (edge : Transition a b) -> (0 seen : PacketEdge ChildRemove edge) -> (0 input : SlotInput scanName (Just ChildRemove) a) ->
  SlotScanFrame scanName scanKey moving ChildRemove edge input
scanChildRemoveFrame scanName scanKey moving {a} {b} (Fired ne ke op tag actual) seen input =
  case seen of
    SeenPacketEdge form _ rightTag => case form of
      RemoveForm => case rightTag of
        Refl => case input of
          RemoveInput {child} empty resident => MkSlotScanFrame (rewrite resident in Refl)
            (nativeChildRemovePermission ne ke scanKey moving child a b empty
              (trans (residentDecisionFrame ne scanName 5 (retireFiber (freshFiber child (ChildOf 2))) a) resident) actual)
            EndInput
