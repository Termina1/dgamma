module DGamma.L2R84CertifyOperationalPacket

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R74OldPacketTrail
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75TapePhaseEvidence
import DGamma.L2R76RemovePairPrefix
import DGamma.L2R77RetirePairPrefix
import DGamma.L2R78FinishPairPrefix
import DGamma.L2R79BeginPairPrefix
import DGamma.L2R77RankedNativeLex
import DGamma.L2R77RemovePrefixTrail
import DGamma.L2R77RetirePrefixTrail
import DGamma.L2R78FinishPrefixTrail
import DGamma.L2R78FinishCatalogPlacement
import DGamma.L2R79BeginPrefixTrail
import DGamma.L2R79BeginCatalogPlacement

import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R78ReadFinishNeighbors
import DGamma.L2R78RetainedFinish
import DGamma.L2R78PlaceFinishBirths
import DGamma.L2R79OldBeginRead
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79PlaceBeginBirths
import DGamma.L2R83InteriorTapePhases
import DGamma.L2R84BeginStructuralRank
import DGamma.L2R84FinishStructuralRank
import DGamma.L2R84RetireStructuralRank
import DGamma.L2R84RemoveStructuralRank
import DGamma.L2R84YieldRankFromOperational
import DGamma.L2R84OperationalPacketCertificates

%default total
%unbound_implicits off

||| Certification runs logically after successful operational replay.
||| It consumes the admitted endpoint families as-is (there is no k=5
||| scanner transfer), derives the four interior families from the k=0
||| scanner, and derives exact descent on all five physical swaps.
export
0 certifyOperationalPacket :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) ->
  (operational : (slot : Fin 4) -> MixedPacketRead actual slot) ->
  (0 oneRetained : RetainedBeginFinish (mixedCoreRest (operational FZ))) ->
  (0 twoRetained : RetainedFinish (mixedCoreRest (operational (FS FZ)))) ->
  OperationalPacketCertificates {actual} operational
certifyOperationalPacket {actual} admitted operational oneRetained twoRetained = MkOperationalPacketCertificates {actual} {operational}
  (macroOriginalPhases admitted) (macroRestoredPhases admitted)
  (interiorTapePhases {actual} operational oneRetained twoRetained (wholePhaseCheck (macroRestoredPhases admitted)))
  (removeStructuralRank admitted (operational (FS (FS (FS FZ)))))
  (retireStructuralRank admitted (operational (FS (FS FZ))) (operational (FS (FS (FS FZ)))))
  (finishStructuralRank admitted (operational (FS FZ)) (operational (FS (FS FZ))) (operational (FS (FS (FS FZ)))) twoRetained)
  (beginStructuralRank admitted (operational FZ) (operational (FS FZ)) (operational (FS (FS FZ))) twoRetained oneRetained)
  (yieldRankFromOperational admitted (operational FZ) oneRetained)
  (placeFinishBirths (readFinishNeighbors (operational (FS (FS FZ))) (operational (FS FZ))))
  beginPlace
  where
    0 beginPlace : BeginCatalogPlacement (operational (FS FZ)) (operational FZ)
    beginPlace = case oldBeginRead actual (mixedCut (operational FZ)) (mixedCut (operational (FS FZ))) of
      (edge ** (link, label, _)) => placeBeginBirths (operational (FS FZ)) (operational FZ)
        twoRetained oneRetained edge link label
