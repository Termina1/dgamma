module DGamma.L2R101LiteralRankedRelocation

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R10PhaseScan
import DGamma.L2R26WordBirth
import DGamma.L2R72PhysicalCut
import DGamma.L2R77RankedNativeLex
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100ReachedWholeTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix

%default total
%unbound_implicits off

||| Scanner and distance conclusions on these two exact native tapes.
||| No placement, attachment, admission, or normalization is encoded.
public export
record LiteralRankedRelocation (ne : DecEq Nat) (ke : DecEq Bool)
    {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} (0 original : Transitions a z)
    {0 root : Nat} {0 moving : Component Bool (\_ => Unit) Unit String}
    (0 birth : LocatedActionOccurrence (OInsert root Root moving) original) (0 ordinal : Nat)
    (0 cut : PhysicalCut (beforeActionOccurrence birth) ordinal) (0 run : RelocatedTape birth cut) where
  constructor MkLiteralRankedRelocation
  0 originalRows : scanRootCatalog 0 (nativeTrailOfChain original) = scanRootCatalog 0 (nativeTrailOfChain (cutPrefix cut)) ++
    MkRootCatalogEntry (ordinal + 5) root moving :: scanRootCatalog (S (ordinal + 5)) (nativeTrailOfChain (afterActionOccurrence birth))
  0 reachedRows : scanRootCatalog 0 (nativeTrailOfChain (reachedWholeTape cut run)) = scanRootCatalog 0 (nativeTrailOfChain (cutPrefix cut)) ++
    MkRootCatalogEntry ordinal root moving :: scanRootCatalog (S (ordinal + 5)) (nativeTrailOfChain (afterActionOccurrence birth))
  0 selectedOriginal : head' (drop (length (scanRootCatalog 0 (nativeTrailOfChain (cutPrefix cut))))
    (scanRootCatalog 0 (nativeTrailOfChain original))) = Just (MkRootCatalogEntry (ordinal + 5) root moving)
  0 selectedReached : head' (drop (length (scanRootCatalog 0 (nativeTrailOfChain (cutPrefix cut))))
    (scanRootCatalog 0 (nativeTrailOfChain (reachedWholeTape cut run)))) = Just (MkRootCatalogEntry ordinal root moving)
  0 suffixEntranceAligned : transitionCount (appendTransitions (beforeActionOccurrence birth)
    (MoreTransitions (locatedTransition birth) NoTransitions)) =
    transitionCount (appendTransitions (cutPrefix cut) (reachedSegment (physicalPacket (relocatedPacket run))))
  0 sharedAnchor : Nat
  0 originalAnchorRead : anchorOf ne ke (nativeTrailOfChain original) (ordinal + 5) = Just sharedAnchor
  0 reachedAnchorRead : anchorOf ne ke (nativeTrailOfChain (reachedWholeTape cut run)) ordinal = Just sharedAnchor
  0 reachedPhaseScan : phaseScanOk ne ke (nativeTrailOfChain (reachedWholeTape cut run)) = True
  0 exactPhysicalGap : rootDistance ne ke (nativeTrailOfChain original) (ordinal + 5) =
    rootDistance ne ke (nativeTrailOfChain (reachedWholeTape cut run)) ordinal + 5
  0 lexAtSelectedRank : RankedNativeLex ne ke (nativeTrailOfChain original) (nativeTrailOfChain (reachedWholeTape cut run))
    root (length (scanRootCatalog 0 (nativeTrailOfChain (cutPrefix cut))))
