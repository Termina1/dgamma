module DGamma.L2R102ComposeObservedRelocation

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R18ReleaseInterval
import DGamma.L2R72CommonExternalPrefix
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R95TransferRegistryAcceptance
import DGamma.L2R100ComposeRelocation
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100GlobalPacketOccurrence
import DGamma.L2R100NativePacketTape
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayOriginalGrammar
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R101CursorControls

%default total
%unbound_implicits off

||| Replay the supplied original grammar from the actual Remove endpoint,
||| then retain that grammar and the old evidence on the composed tape.
export
composeObservedRelocation : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions a z} -> {root : Nat} -> {moving : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) original) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (child : Component Bool (\_ => Unit) Unit String) ->
  (packet : ExternalPacketTape (fst (packetEdgeDictionaries (locatedTransition birth)))
    (snd (packetEdgeDictionaries (locatedTransition birth))) root moving child (cutSuffix cut) (locatedTransition birth)) ->
  (0 oldWord : nativeRequests (cutSuffix cut) = (OInsert 5 (ChildOf 2) child, OInsertTag) :: cursorControls (Just OwnerBegin)) ->
  (0 empty : EmptyChildPayload child) -> (grammar : OriginalSuffixGrammar (afterActionOccurrence birth)) ->
  Subset (RelocatedTape birth cut) (\run =>
    (nativeRequests (cutSuffix cut) = (OInsert 5 (ChildOf 2) (relocatedChild run), OInsertTag) :: cursorControls (Just OwnerBegin),
      EmptyChildPayload (relocatedChild run), OriginalSuffixGrammar (afterActionOccurrence birth)))
composeObservedRelocation {original} {root} {moving} birth {ordinal} cut child packet oldWord empty grammar =
  case replayOriginalGrammar grammar (removalState (physicalPacket packet)) (removalSnapshot (physicalPacket packet))
      (\ne, ke => transferRegistryAcceptance
        (fst (packetEdgeDictionaries (locatedTransition birth))) ne
        (snd (packetEdgeDictionaries (locatedTransition birth))) ke
        (removalState (physicalPacket packet)) (removalValid (physicalPacket packet))) of
    suffix => retainEvidence suffix (composeRelocation birth cut child packet suffix)
  where
    -- Keep constructor ownership of the child. An opaque composed record
    -- is used only for source fields whose types do not mention its child.
    retainEvidence : (suffix : ReplayedSuffix (afterActionOccurrence birth) (removalState (physicalPacket packet))) ->
      (0 sourceFacts : RelocatedTape birth cut) ->
      Subset (RelocatedTape birth cut) (\run =>
        (nativeRequests (cutSuffix cut) = (OInsert 5 (ChildOf 2) (relocatedChild run), OInsertTag) :: cursorControls (Just OwnerBegin),
          EmptyChildPayload (relocatedChild run), OriginalSuffixGrammar (afterActionOccurrence birth)))
    retainEvidence suffix sourceFacts =
      Element (MkRelocatedTape child packet suffix (originalSplice sourceFacts) (lateRootOrdinal sourceFacts)
        (DPair.fst earlySite) (DPair.fst removeSite) earlyOrdinal removeOrdinal reachedTailOrdinal wholeExternal)
        (oldWord, empty, grammar)
      where
        0 packetRun : Transitions (cutState cut) (removalState (physicalPacket packet))
        packetRun = reachedSegment (physicalPacket packet)

        0 replayRun : Transitions (removalState (physicalPacket packet)) (suffixDestination suffix)
        replayRun = suffixTape suffix

        0 earlySite : (site : LocatedActionOccurrence (OInsert root Root moving)
          (appendTransitions (cutPrefix cut) (appendTransitions packetRun replayRun)) **
          locatedActionOrdinal site = transitionCount (cutPrefix cut) + locatedActionOrdinal (localEarlyRoot packet))
        earlySite = globalPacketOccurrence (cutPrefix cut) (localEarlyRoot packet) replayRun

        0 removeSite : (site : LocatedActionOccurrence (ORemove 5)
          (appendTransitions (cutPrefix cut) (appendTransitions packetRun replayRun)) **
          locatedActionOrdinal site = transitionCount (cutPrefix cut) + locatedActionOrdinal (localRemove packet))
        removeSite = globalPacketOccurrence (cutPrefix cut) (localRemove packet) replayRun

        0 earlyOrdinal : locatedActionOrdinal (DPair.fst earlySite) = ordinal
        earlyOrdinal = trans (DPair.snd earlySite)
          (trans (cong (transitionCount (cutPrefix cut) +) (localEarlyOrdinal packet))
            (trans (cong (+ 0) (cutCount cut)) (plusZeroRightNeutral ordinal)))

        0 removeOrdinal : locatedActionOrdinal (DPair.fst removeSite) = ordinal + 5
        removeOrdinal = trans (DPair.snd removeSite)
          (trans (cong (transitionCount (cutPrefix cut) +) (localRemoveOrdinal packet)) (cong (+ 5) (cutCount cut)))

        0 reachedTailOrdinal : transitionCount (appendTransitions (cutPrefix cut) packetRun) = ordinal + 6
        reachedTailOrdinal = trans (releaseAppendCount (cutPrefix cut) packetRun)
          (trans (cong (+ transitionCount packetRun) (cutCount cut)) (cong (ordinal +) (reachedPacketWidth packet)))

        0 wholeExternal : (observe : DecEq Nat) -> SameExternalOrchestration observe original
          (appendTransitions (cutPrefix cut) (appendTransitions packetRun replayRun))
        wholeExternal observe = replace {p = \old => SameExternalOrchestration observe old
            (appendTransitions (cutPrefix cut) (appendTransitions packetRun replayRun))} (originalSplice sourceFacts)
          (commonExternalPrefix observe (cutPrefix cut)
            (appendTransitions (cutSuffix cut) (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth)))
            (appendTransitions packetRun replayRun)
            (externalPacketSplice packet observe (afterActionOccurrence birth) replayRun (suffixSameExternal suffix observe)))
