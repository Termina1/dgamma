module DGamma.L2R100ComposeRelocation

import Data.DPair
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R18ReleaseInterval
import DGamma.L2R72CommonExternalPrefix
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100GlobalPacketOccurrence
import DGamma.L2R100NativePacketTape
import DGamma.L2R100OriginalAtCut
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix

%default total
%unbound_implicits off

||| Compose the native common prefix, the one packet, and the one replay.
||| No endpoint is identified as a state record, and no evaluator is called.
export
composeRelocation : {0 first, final : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions first final} -> {root : Nat} -> {moving : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) original) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (child : Component Bool (\_ => Unit) Unit String) ->
  (packet : ExternalPacketTape (fst (packetEdgeDictionaries (locatedTransition birth)))
    (snd (packetEdgeDictionaries (locatedTransition birth))) root moving child (cutSuffix cut) (locatedTransition birth)) ->
  ReplayedSuffix (afterActionOccurrence birth) (removalState (physicalPacket packet)) -> RelocatedTape birth cut
composeRelocation {first} {final} {original} {root} {moving} birth {ordinal} cut child packet suffix =
  MkRelocatedTape child packet suffix (originalAtCut birth cut) oldOrdinal
    (DPair.fst earlySite) (DPair.fst removeSite) earlyOrdinal removeOrdinal reachedTailOrdinal wholeExternal
  where
    0 oldOrdinal : locatedActionOrdinal birth = ordinal + 5
    oldOrdinal = trans (cong transitionCount (sym (cutSplit cut)))
      (trans (releaseAppendCount (cutPrefix cut) (cutSuffix cut))
        (trans (cong (+ transitionCount (cutSuffix cut)) (cutCount cut)) (cong (ordinal +) (originalCoreWidth packet))))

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
        (appendTransitions (cutPrefix cut) (appendTransitions packetRun replayRun))} (originalAtCut birth cut)
      (commonExternalPrefix observe (cutPrefix cut)
        (appendTransitions (cutSuffix cut) (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth)))
        (appendTransitions packetRun replayRun)
        (externalPacketSplice packet observe (afterActionOccurrence birth) replayRun (suffixSameExternal suffix observe)))
