module DGamma.L2R101LiteralReachedCatalog

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R5RootCatalog
import DGamma.L2R26WordBirth
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R82WordCatalog
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100ReachedWholeTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R101CatalogNativeSplit
import DGamma.L2R101CatalogReadsRequests

%default total
%unbound_implicits off

||| The actual reached packet contributes exactly its early Root. The
||| reached suffix catalog equals the original suffix catalog at k+6,
||| including all component payloads in order and their physical ordinals.
export
0 literalReachedCatalog : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {original : Transitions a z} ->
  {root : Nat} -> {moving : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) original) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (run : RelocatedTape birth cut) ->
  scanRootCatalog 0 (nativeTrailOfChain (reachedWholeTape cut run)) = scanRootCatalog 0 (nativeTrailOfChain (cutPrefix cut)) ++
    MkRootCatalogEntry ordinal root moving :: scanRootCatalog (S (ordinal + 5)) (nativeTrailOfChain (afterActionOccurrence birth))
literalReachedCatalog ne ke {root} {moving} birth {ordinal} cut run =
  trans (catalogNativeSplit ne ke moving 0 (cutPrefix cut) (appendTransitions packet tail))
    (cong (scanRootCatalog 0 (nativeTrailOfChain (cutPrefix cut)) ++)
      (trans (cong (\off => scanRootCatalog off (nativeTrailOfChain (appendTransitions packet tail)))
        (trans (plusZeroRightNeutral (transitionCount (cutPrefix cut))) (cutCount cut))) afterCommon))
  where
    0 packet : Transitions (cutState cut) (removalState (physicalPacket (relocatedPacket run)))
    packet = reachedSegment (physicalPacket (relocatedPacket run))

    0 tail : Transitions (removalState (physicalPacket (relocatedPacket run))) (suffixDestination (relocatedSuffix run))
    tail = suffixTape (relocatedSuffix run)

    0 packetCatalog : scanRootCatalog ordinal (nativeTrailOfChain packet) = [MkRootCatalogEntry ordinal root moving]
    packetCatalog = trans (catalogReadsRequests ordinal packet)
      (cong (\word => wordCatalog ordinal (map fst word)) (reachedWord (physicalPacket (relocatedPacket run))))

    0 suffixCatalog : scanRootCatalog (transitionCount packet + ordinal) (nativeTrailOfChain tail) =
      scanRootCatalog (S (ordinal + 5)) (nativeTrailOfChain (afterActionOccurrence birth))
    suffixCatalog = trans (cong (\off => scanRootCatalog off (nativeTrailOfChain tail))
      (trans (cong (+ ordinal) (reachedPacketWidth (relocatedPacket run))) (cong S (plusCommutative 5 ordinal))))
      (trans (catalogReadsRequests (S (ordinal + 5)) tail)
        (trans (cong (\word => wordCatalog (S (ordinal + 5)) (map fst word)) (sym (suffixSameWord (relocatedSuffix run))))
          (sym (catalogReadsRequests (S (ordinal + 5)) (afterActionOccurrence birth)))))

    0 afterCommon : scanRootCatalog ordinal (nativeTrailOfChain (appendTransitions packet tail)) =
      MkRootCatalogEntry ordinal root moving :: scanRootCatalog (S (ordinal + 5)) (nativeTrailOfChain (afterActionOccurrence birth))
    afterCommon = trans (catalogNativeSplit ne ke moving ordinal packet tail) (cong2 (++) packetCatalog suffixCatalog)
