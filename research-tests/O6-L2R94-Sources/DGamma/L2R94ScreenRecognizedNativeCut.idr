module DGamma.L2R94ScreenRecognizedNativeCut

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanSpine
import DGamma.L2R94ScanNativePacketAtCut
import DGamma.L2R94LocatedRootClosesSlotScan

%default total
%unbound_implicits off

||| On a shape failure return its original witnessed explanation. On
||| acceptance return the slot-owned spine and the erased CP3 permission
||| for this proposed cut; no evaluator is called and no earlier cut chosen.
export
screenRecognizedNativeCut : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions a z} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) tape) -> {0 ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  Either (PacketSpineFailure (Just ChildBirth) (cutSuffix cut))
    (Subset (SlotScanSpine (fst (packetEdgeDictionaries (locatedTransition birth)))
      (snd (packetEdgeDictionaries (locatedTransition birth))) comp (Just ChildBirth) (cutTrail cut) BirthInput)
      (\_ => DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit)
        (fst (packetEdgeDictionaries (locatedTransition birth))) (snd (packetEdgeDictionaries (locatedTransition birth))) comp 0 (cutTrail cut) = True))
screenRecognizedNativeCut {comp} birth cut =
  case scanNativePacketAtCut (fst (packetEdgeDictionaries (locatedTransition birth)))
    (snd (packetEdgeDictionaries (locatedTransition birth))) comp cut of
    Left mismatch => Left mismatch
    Right spine => Right (Element spine (locatedRootClosesSlotScan birth cut spine))
