module DGamma.L2R84FactorizeFromOperationalReads

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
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
import DGamma.L2R79OldBeginRead
import DGamma.L2R79RetainedBeginFinish

import DGamma.L2R75CheckedMixedPacket
import DGamma.L2R75PrimitivePacketLeg
import DGamma.L2R75PacketPrimitiveFactorization
import DGamma.L2R76FirstPrimitiveRemoveLeg
import DGamma.L2R77ReadRetireNeighbors
import DGamma.L2R77SecondPrimitiveRetireLeg
import DGamma.L2R78ThirdPrimitiveFinishLeg
import DGamma.L2R79FourthPrimitiveBeginLeg
import DGamma.L2R80FifthPrimitiveYieldLeg
import DGamma.L2R84OperationalPacketCertificates
import DGamma.L2R84CertifyOperationalPacket

%default total
%unbound_implicits off

||| Factorize the admitted packet on the four supplied successful replays.
||| The same tape appears on both neighboring legs and is returned unchanged.
||| Rank, phase, placement, external order and native endpoint evidence are
||| built or retained on these literal tapes, without the legacy assessors.
||| This does not produce a successful replay or inhabit the unconditional
||| PacketPrimitiveFactorizationObligation.
export
factorizeFromOperationalReads :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) ->
  (operational : (slot : Fin 4) -> MixedPacketRead actual slot) ->
  (0 oneRetained : RetainedBeginFinish (mixedCoreRest (operational FZ))) ->
  (0 twoRetained : RetainedFinish (mixedCoreRest (operational (FS FZ)))) ->
  Subset (PacketPrimitiveFactorization actual admitted) (\result =>
    ((slot : Fin 4) -> interiorRead (intermediates result slot) = operational slot,
      OperationalPacketCertificates {actual} operational))
factorizeFromOperationalReads {actual} admitted operational oneRetained twoRetained = Element built (literal, certified)
  where
    0 certified : OperationalPacketCertificates {actual} operational
    certified = certifyOperationalPacket admitted operational oneRetained twoRetained

    views : (slot : Fin 4) -> CheckedMixedPacket actual slot
    views slot = MkCheckedMixedPacket (operational slot) (mixedPhaseFamilies certified slot)

    0 beginLeg : PrimitivePacketLeg (mixedPacketTrail (operational (FS FZ))) (mixedPacketTrail (operational FZ))
      root comp (LBegin 2) (transitionCount (passagePrefix (reachedPassage actual)) + 1)
    beginLeg = case oldBeginRead actual (mixedCut (operational FZ)) (mixedCut (operational (FS FZ))) of
      (edge ** (link, label, _)) => fourthPrimitiveBeginLeg (operational (FS (FS FZ))) (operational (FS FZ)) (operational FZ)
        twoRetained oneRetained edge link label (beginStructural certified)

    built : PacketPrimitiveFactorization actual admitted
    built = MkPacketPrimitiveFactorization views
      (firstPrimitiveRemoveLeg (operational (FS (FS (FS FZ)))) (nativeLex (removeStructural certified)))
      (secondPrimitiveRetireLeg (readRetireNeighbors (operational (FS (FS (FS FZ)))) (operational (FS (FS FZ)))) (retireStructural certified))
      (thirdPrimitiveFinishLeg (readFinishNeighbors (operational (FS (FS FZ))) (operational (FS FZ))) twoRetained (finishStructural certified))
      beginLeg
      (fifthPrimitiveYieldLeg (operational FZ) oneRetained (yieldStructural certified))

    0 literal : (slot : Fin 4) -> interiorRead (intermediates built slot) = operational slot
    literal slot = Refl
