module DGamma.L2R101CertifyLiteralRelocation

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R10PhaseScan
import DGamma.L2R26WordBirth
import DGamma.L2R72PhysicalCut
import DGamma.L2R74QuietExtension
import DGamma.L2R75NativeRequests
import DGamma.L2R77RankedNativeLex
import DGamma.L2R82PassageEarlierDistances
import DGamma.L2R82RankFromCatalogSplice
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R100AlignedSuffixEntrance
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100ReachedWholeTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R101CursorControls
import DGamma.L2R101ForcedGapFive
import DGamma.L2R101LiteralOriginalCatalog
import DGamma.L2R101LiteralQuietExtensions
import DGamma.L2R101LiteralRankedRelocation
import DGamma.L2R101LiteralReachedCatalog
import DGamma.L2R101RelocatedPhaseScan
import DGamma.L2R101SelectedAtSpliceRank

%default total
%unbound_implicits off

||| On a supplied R100 success and the literal original-side word, payload
||| and suffix grammar, build the ordered inventory, exact lex decrease,
||| and reached scanner phase acceptance. No second execution is supplied.
export
0 certifyLiteralRelocation : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> (original : Transitions a z) ->
  {root : Nat} -> {moving : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) original) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (run : RelocatedTape birth cut) ->
  (0 originalWord : nativeRequests (cutSuffix cut) = (OInsert 5 (ChildOf 2) (relocatedChild run), OInsertTag) :: cursorControls (Just OwnerBegin)) ->
  (0 empty : EmptyChildPayload (relocatedChild run)) -> (0 grammar : OriginalSuffixGrammar (afterActionOccurrence birth)) ->
  (0 forced : ForcedOnTrace ne ke (nativeTrailOfChain original) (locatedActionOrdinal birth)) ->
  (0 accepted : phaseScanOk ne ke (nativeTrailOfChain original) = True) ->
  LiteralRankedRelocation ne ke original birth ordinal cut run
certifyLiteralRelocation ne ke {a} {z} original {root} {moving} birth {ordinal} cut run originalWord empty grammar forced accepted =
  case literalQuietExtensions ne ke birth cut run originalWord empty grammar of
    (oldQuiet, newQuiet) => case forcedGapFive ne ke root moving base left right oldQuiet newQuiet later oldAtCount newAtCount forcedAtCount of
      (anchor ** (oldAnchor, newAnchor, strict, exact)) =>
        MkLiteralRankedRelocation oldSplit newSplit
          (trans (cong (\rows => head' (drop (length prior) rows)) oldSplit)
            (selectedAtSpliceRank prior (MkRootCatalogEntry (ordinal + 5) root moving) later))
          (trans (cong (\rows => head' (drop (length prior) rows)) newSplit)
            (selectedAtSpliceRank prior (MkRootCatalogEntry ordinal root moving) later))
          (alignedSuffixEntrance birth cut run) anchor
          (replace {p = \k => anchorOf ne ke left (k + 5) = Just anchor} (cutCount cut) oldAnchor)
          (replace {p = \k => anchorOf ne ke right k = Just anchor} (cutCount cut) newAnchor)
          (relocatedPhaseScan ne ke root moving base left right oldQuiet newQuiet later oldAtCount newAtCount accepted)
          (replace {p = \k => rootDistance ne ke left (k + 5) = rootDistance ne ke right k + 5} (cutCount cut) exact)
          (rankFromCatalogSplice ne ke left right prior later root moving (ordinal + 5) ordinal oldSplit newSplit
            (passageEarlierDistances oldQuiet newQuiet base left right)
            (replace {p = \k => LT (rootDistance ne ke right k) (rootDistance ne ke left (k + 5))} (cutCount cut) strict))
  where
    0 base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (cutPrefix cut)
    base = nativeTrailOfChain (cutPrefix cut)

    0 left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) original
    left = nativeTrailOfChain original

    0 right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (reachedWholeTape cut run)
    right = nativeTrailOfChain (reachedWholeTape cut run)

    0 prior : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))
    prior = scanRootCatalog 0 base

    0 later : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))
    later = scanRootCatalog (S (ordinal + 5)) (nativeTrailOfChain (afterActionOccurrence birth))

    0 oldSplit : scanRootCatalog 0 left = prior ++ MkRootCatalogEntry (ordinal + 5) root moving :: later
    oldSplit = literalOriginalCatalog ne ke birth cut (relocatedChild run) originalWord (originalCoreWidth (relocatedPacket run))

    0 newSplit : scanRootCatalog 0 right = prior ++ MkRootCatalogEntry ordinal root moving :: later
    newSplit = literalReachedCatalog ne ke birth cut run

    0 oldAtCount : scanRootCatalog 0 left = prior ++ MkRootCatalogEntry (transitionCount (cutPrefix cut) + 5) root moving :: later
    oldAtCount = replace {p = \k => scanRootCatalog 0 left = prior ++ MkRootCatalogEntry (k + 5) root moving :: later}
      (sym (cutCount cut)) oldSplit

    0 newAtCount : scanRootCatalog 0 right = prior ++ MkRootCatalogEntry (transitionCount (cutPrefix cut)) root moving :: later
    newAtCount = replace {p = \k => scanRootCatalog 0 right = prior ++ MkRootCatalogEntry k root moving :: later}
      (sym (cutCount cut)) newSplit

    0 forcedAtCount : ForcedOnTrace ne ke left (transitionCount (cutPrefix cut) + 5)
    forcedAtCount = replace {p = ForcedOnTrace ne ke left}
      (trans (lateRootOrdinal run) (cong (+ 5) (sym (cutCount cut)))) forced
