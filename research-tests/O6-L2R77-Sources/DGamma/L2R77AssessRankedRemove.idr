module DGamma.L2R77AssessRankedRemove

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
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
import DGamma.L2R76RemovePairPrefix
import Data.Vect
import DGamma.Coeffects
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R18NativePassage
import DGamma.L2R18PhaseLexMove
import DGamma.L2R74NativeCatalogLex
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75PrimitivePacketLeg
import DGamma.L2R76FirstRemoveEndpoints
import DGamma.L2R76FirstRemoveExternal
import DGamma.L2R76FirstRemoveGeometry
import Data.List.Elem
import DGamma.L2R6ForcedScan
import DGamma.L2R10PhaseScan
import DGamma.L2R73AcceptedAnchorSeed
import DGamma.L2R73CertifiedSeedPhase
import DGamma.L2R75MixedPacketRefusal
import DGamma.L2R75TapePhaseEvidence
import DGamma.L2R75TryMixedPacket
import DGamma.L2R76AssessRemovePhases
import DGamma.L2R76FirstPrimitiveRemoveLeg

import DGamma.L2R77CheckRemoveRank
import DGamma.L2R77RankedNativeLex
import DGamma.L2R77RankLexRefusal
import DGamma.L2R77RemovePrefixTrail

%default total
%unbound_implicits off

||| Given the reached k=4 replay, check both phases and strict descent at
||| the exact rank of the two located births; only then package the leg.
export
assessRankedRemove : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  Either (Either (Either
    (Not (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) = True))
    (Not (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle) = True))) RankLexRefusal)
    (Subset
      ((TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual),
        TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle)),
       RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) (mixedPacketTrail middle) root
         (length (scanRootCatalog 0 (removePrefixTrail actual (mixedCut middle)))))
      (\_ => PrimitivePacketLeg (originalMacroTrail actual) (mixedPacketTrail middle) root comp (ORemove 5)
        (transitionCount (passagePrefix (reachedPassage actual)) + 4)))
assessRankedRemove {actual} middle = case assessRemovePhases {actual} middle of
  Left refused => Left (Left refused)
  Right phases => case checkRemoveRank {actual} middle of
    Left refused => Left (Right refused)
    Right ranked => Right (Element (phases, ranked) (firstPrimitiveRemoveLeg {actual} middle (nativeLex ranked)))
