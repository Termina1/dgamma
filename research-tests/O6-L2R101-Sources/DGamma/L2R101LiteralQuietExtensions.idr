module DGamma.L2R101LiteralQuietExtensions

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R26WordBirth
import DGamma.L2R72PhysicalCut
import DGamma.L2R74QuietExtension
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R6ForcedScan
import DGamma.L2R32PhysicalCuts
import DGamma.L2R101ControlSourceReads
import DGamma.L2R75NativeRequests
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100ReachedWholeTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R101CursorControls
import DGamma.L2R101ObserveOriginalCuts
import DGamma.L2R101ObservedChildCut
import DGamma.L2R101ObserveReachedCuts
import DGamma.L2R101QuietFromObservedCuts

%default total
%unbound_implicits off

||| Native scanner-ready splits of the original and the reached whole run.
||| The common prefix is literal; quietness was proved for every seed.
export
0 literalQuietExtensions : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {root : Nat} -> {moving : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (run : RelocatedTape birth cut) ->
  (0 oldWord : nativeRequests (cutSuffix cut) = (OInsert 5 (ChildOf 2) (relocatedChild run), OInsertTag) :: cursorControls (Just OwnerBegin)) ->
  (0 empty : EmptyChildPayload (relocatedChild run)) -> (0 grammar : OriginalSuffixGrammar (afterActionOccurrence birth)) ->
  (QuietExtension ne ke (cutPrefix cut) tape, QuietExtension ne ke (cutPrefix cut) (reachedWholeTape cut run))
literalQuietExtensions ne ke birth cut run oldWord empty grammar =
  (MkQuietExtension oldTail (nativeTrailOfChain oldTail) (originalSplice run)
    (\seed => quietFromObservedCuts (observeOriginalCuts ne ke seed (relocatedChild run) empty birth cut oldWord grammar)),
   MkQuietExtension newTail (nativeTrailOfChain newTail) Refl
    (\seed => quietFromObservedCuts (observeReachedCuts ne ke seed birth cut run empty grammar)))
  where
    0 oldTail : Transitions (cutState cut) z
    oldTail = appendTransitions (cutSuffix cut) (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth))

    0 newTail : Transitions (cutState cut) (suffixDestination (relocatedSuffix run))
    newTail = appendTransitions (reachedSegment (physicalPacket (relocatedPacket run))) (suffixTape (relocatedSuffix run))
