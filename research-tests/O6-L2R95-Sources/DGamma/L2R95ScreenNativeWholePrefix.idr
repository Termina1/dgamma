module DGamma.L2R95ScreenNativeWholePrefix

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
import DGamma.L2R94ScreenRecognizedNativeCut
import DGamma.L2R95LiftNativeCutScreen

%default total
%unbound_implicits off

||| Keep the original refusal or spine. In the success arm read CP3
||| compatibility at the requested ordinal on the original whole prefix.
export
screenNativeWholePrefix : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions a z} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) tape) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  (0 prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)) ->
  Either (PacketSpineFailure (Just ChildBirth) (cutSuffix cut))
    (Subset (SlotScanSpine (fst (packetEdgeDictionaries (locatedTransition birth)))
      (snd (packetEdgeDictionaries (locatedTransition birth))) comp (Just ChildBirth) (cutTrail cut) BirthInput)
      (\_ => DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit)
        (fst (packetEdgeDictionaries (locatedTransition birth))) (snd (packetEdgeDictionaries (locatedTransition birth))) comp ordinal prior = True))
screenNativeWholePrefix birth cut prior =
  case screenRecognizedNativeCut birth cut of
    Left mismatch => Left mismatch
    Right (Element spine zeroPositive) => Right (Element spine (liftNativeCutScreen birth cut prior zeroPositive))
