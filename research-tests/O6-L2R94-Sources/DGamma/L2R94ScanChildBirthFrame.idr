module DGamma.L2R94ScanChildBirthFrame

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketActionForm
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R93PacketPayload
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdge
import DGamma.L2R93CheckedChildBirthLookup
import DGamma.L2R93NativeChildBirthPermission
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame

%default total
%unbound_implicits off

||| The authentic checked prepend gives the exact installed child at Begin.
export
0 scanChildBirthFrame : (scanName : DecEq Nat) -> (scanKey : DecEq Bool) ->
  (moving : Component Bool (\_ => Unit) Unit String) -> {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (edge : Transition a b) -> (0 seen : PacketEdge ChildBirth edge) -> (0 input : SlotInput scanName (Just ChildBirth) a) ->
  SlotScanFrame scanName scanKey moving ChildBirth edge input
scanChildBirthFrame scanName scanKey moving {a} {b} (Fired ne ke op tag actual) seen input =
  case seen of
    SeenPacketEdge form empty rightTag => case form of
      ChildForm {comp} => case rightTag of
        Refl => MkSlotScanFrame Refl (nativeChildBirthPermission ne ke scanKey moving comp a b empty actual)
          (BeginInput empty (checkedChildBirthLookup ne scanName ke comp a b actual))
