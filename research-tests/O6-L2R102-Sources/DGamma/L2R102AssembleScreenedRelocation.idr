module DGamma.L2R102AssembleScreenedRelocation

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine
import DGamma.L2R99OriginalChildObservation
import DGamma.L2R99RelocatedNativePacket
import DGamma.L2R99ScreenedNativeRelocation
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100FlattenNativeReadbacks
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100RelocatedTape
import DGamma.L2R101CursorControls
import DGamma.L2R102ComposeObservedRelocation
import DGamma.L2R102PacketFromObservedCells

%default total
%unbound_implicits off

||| Take the exact R99 success on this cut. Flatten once and keep the
||| screen witness, observed original word, payload and replay grammar.
export
assembleScreenedRelocation : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions a z} -> {root : Nat} -> {moving : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) original) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> {0 screen : Bool} ->
  ScreenedNativeRelocation (fst (packetEdgeDictionaries (locatedTransition birth)))
    (snd (packetEdgeDictionaries (locatedTransition birth))) root moving screen (cutTrail cut) (locatedTransition birth) ->
  OriginalSuffixGrammar (afterActionOccurrence birth) ->
  Subset (RelocatedTape birth cut) (\run => (screen = True,
    nativeRequests (cutSuffix cut) = (OInsert 5 (ChildOf 2) (relocatedChild run), OInsertTag) :: cursorControls (Just OwnerBegin),
    EmptyChildPayload (relocatedChild run), OriginalSuffixGrammar (afterActionOccurrence birth)))
assembleScreenedRelocation {root} {moving} birth cut {screen} screened grammar =
  case readScreened screened of
    (child ** Element packet evidence) =>
      case composeObservedRelocation birth cut child packet (fst (snd evidence)) (snd (snd evidence)) grammar of
        Element run sourceEvidence => Element run (fst evidence, sourceEvidence)
  where
    -- Keep literal trail and core as indices, not projected constructor
    -- patterns on the physical cut. Instantiate them at this cut above.
    readScreened : {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} ->
      {0 x, y, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 core : Transitions x y} ->
      {0 literal : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) core} -> {0 edge : Transition y last} ->
      ScreenedNativeRelocation sn sk root moving screen literal edge ->
      (child : Component Bool (\_ => Unit) Unit String **
        Subset (ExternalPacketTape (fst (packetEdgeDictionaries edge)) (snd (packetEdgeDictionaries edge))
          root moving child core edge) (\_ => (screen = True,
            nativeRequests core = (OInsert 5 (ChildOf 2) child, OInsertTag) :: cursorControls (Just OwnerBegin),
            EmptyChildPayload child)))
    readScreened (ScreenedNativePacketReached positive reached) =
      case packetFromObservedCells {root} {moving} (flattenNativeReadbacks {root} {moving} reached) of
        (child ** Element packet evidence) => (child ** Element packet (positive, evidence))
