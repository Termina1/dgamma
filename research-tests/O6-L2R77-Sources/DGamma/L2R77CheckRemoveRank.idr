module DGamma.L2R77CheckRemoveRank

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75CheckedReplay
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75OldPacketRoot
import DGamma.L2R75ExchangeRootSlots
import DGamma.L2R75MixedRootOccurrence
import DGamma.L2R75MixedRootSlot
import DGamma.L2R76RemovePairPrefix
import DGamma.L2R77RemovePrefixCount

import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R77RankedNativeLex
import DGamma.L2R77RankLexRefusal
import DGamma.L2R77ReadRankedCatalogLex
import DGamma.L2R77RemovePrefixTrail

%default total
%unbound_implicits off

||| Executable check at exactly the number of roots in removePairPrefix.
||| removeOldCatalog and removeNewCatalog locate the two rows at that
||| join, using prefixCatalogExact for this runtime trail. Earlier equal
||| names are never consulted in selecting the strict coordinate.
export
checkRemoveRank : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  Either RankLexRefusal (RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries)
    (originalMacroTrail actual) (mixedPacketTrail middle) root
    (length (scanRootCatalog 0 (removePrefixTrail actual (mixedCut middle)))))
checkRemoveRank {root} {actual} middle =
  readRankedCatalogLex (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual)
    (mixedPacketTrail middle) root (length (scanRootCatalog 0 (removePrefixTrail actual (mixedCut middle))))
