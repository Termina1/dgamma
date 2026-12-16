module DGamma.L2R94ScanChildRetireFrame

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
import DGamma.L2R93CheckedChildRetireLookup
import DGamma.L2R93NativeChildRetirePermission
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame

%default total
%unbound_implicits off

||| Classify Retire from the child's real source row, then read the native
||| replacement at its actual destination, the Remove source.
export
0 scanChildRetireFrame : (scanName : DecEq Nat) -> (scanKey : DecEq Bool) ->
  (moving : Component Bool (\_ => Unit) Unit String) -> {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (edge : Transition a b) -> (0 seen : PacketEdge ChildRetire edge) -> (0 input : SlotInput scanName (Just ChildRetire) a) ->
  SlotScanFrame scanName scanKey moving ChildRetire edge input
scanChildRetireFrame scanName scanKey moving {a} {b} (Fired ne ke op tag actual) seen input =
  case seen of
    SeenPacketEdge form _ rightTag => case form of
      RetireForm => case rightTag of
        Refl => case input of
          RetireInput {child} empty resident => MkSlotScanFrame (rewrite resident in Refl)
            (nativeChildRetirePermission ne ke scanKey moving child a b
              (trans (residentDecisionFrame ne scanName 5 (freshFiber child (ChildOf 2)) a) resident) actual)
            (RemoveInput empty (checkedChildRetireLookup ne scanName ke (freshFiber child (ChildOf 2)) a b
              (trans (residentDecisionFrame ne scanName 5 (freshFiber child (ChildOf 2)) a) resident) actual))
