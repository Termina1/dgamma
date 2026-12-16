module DGamma.L2R77AssessFirstTwoPacketLegs

import Data.DPair
import Data.Fin
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R76NativeResidual
import DGamma.L2R76NativeResidualAppend
import DGamma.L2R76NativePacketRemove
import DGamma.L2R77NativePacketRetire

import DGamma.Coeffects
import DGamma.Effects
import DGamma.L2R2SmallStates
import DGamma.L2R76FourCutRemove
import DGamma.L2R77ThreeCutResidual
import DGamma.L2R77BridgeResiduals

import DGamma.L2R75NativeRequests
import DGamma.L2R77OldRetireBridge
import DGamma.L2R77ThreeCutRequests
import DGamma.L2R77ReadNativeRequestHead

import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R76NativeRequestCount
import DGamma.L2R77NativeWidthTwo

import DGamma.L2R75MixedPacketTape
import DGamma.L2R76RemovePairPrefix
import DGamma.L2R76MixedRemovePairSplit
import DGamma.L2R77RetirePairPrefix
import DGamma.L2R77MixedRootEdge
import DGamma.L2R77RetirePrefixLink

import DGamma.L2R76MixedRemoveRead
import DGamma.L2R77MixedThreeRead
import DGamma.L2R77OldRetireRead
import DGamma.L2R77RetireOldSplit
import DGamma.L2R77RetireNewSplit
import DGamma.L2R77RetireNeighbors

import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R26WordBirth
import DGamma.L2R76NativeWordFromRequests
import DGamma.L2R77MixedSuffixRequestsSame
import DGamma.L2R77NativeChainHeadWord

import DGamma.L2R18NativePassage
import DGamma.L2R77RetireContinuationWord

import DGamma.Coeffects
import DGamma.Effects
import DGamma.L2R2SmallStates
import DGamma.L2R5RootCatalog
import DGamma.L2R8NativeWords
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75MixedRootOccurrence
import DGamma.L2R77CatalogOldCross
import DGamma.L2R77PrefixCatalogExact
import DGamma.L2R77RetirePrefixTrail
import DGamma.L2R77RetireRootSlots
import DGamma.L2R77SecondRetireGeometry

import Data.Vect
import DGamma.L2R5Extensional
import DGamma.L2R6Anchors
import DGamma.L2R18PhaseLexMove
import DGamma.L2R74NativeCatalogLex
import DGamma.L2R75PrimitivePacketLeg
import DGamma.L2R77RankedNativeLex
import DGamma.L2R77RetirePrefixCount
import DGamma.L2R77SecondRetireContinuations
import DGamma.L2R77SecondRetireExternal

import Data.List.Elem
import DGamma.L2R6ForcedScan
import DGamma.L2R10PhaseScan
import DGamma.L2R73AcceptedAnchorSeed
import DGamma.L2R73CertifiedSeedPhase
import DGamma.L2R75TapePhaseEvidence
import DGamma.L2R77RankLexRefusal
import DGamma.L2R77CheckRetireRank
import DGamma.L2R77CheckReachedPhases
import DGamma.L2R77ReadRetireNeighbors
import DGamma.L2R77SecondPrimitiveRetireLeg

import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R76RemovePairPrefix
import DGamma.L2R77RemovePrefixTrail

import DGamma.L2R75MixedPacketRefusal

import DGamma.L2R75TryMixedPacket
import DGamma.L2R77AssessRankedRemove
import DGamma.L2R77AssessRankedRetire
import DGamma.L2R77FirstTwoPacketLegs
import DGamma.L2R77FirstTwoRefusal

%default total
%unbound_implicits off

||| Attempt only the first two adjacent moves on the R72 restoration.
||| No extra replay or phase assumption links the legs: the k=4 read and
||| its rebuilt phase family are reused literally. No success is assumed.
export
assessFirstTwoPacketLegs : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> Either (FirstTwoRefusal actual) (FirstTwoPacketLegs actual)
assessFirstTwoPacketLegs actual = case tryMixedPacket actual (FS (FS (FS FZ))) of
  Left refused => Left (RemoveReplayRefused refused)
  Right four => case assessRankedRemove four of
    Left (Left (Left refused)) => Left (OriginalPhaseRefused refused)
    Left (Left (Right refused)) => Left (FourPhaseRefused four refused)
    Left (Right refused) => Left (RemoveRankRefused four refused)
    Right (Element ((sourcePhase, sharedPhase), removeLex) firstLeg) => case tryMixedPacket actual (FS (FS FZ)) of
      Left refused => Left (RetireReplayRefused refused)
      Right three => case assessRankedRetire four three sharedPhase of
        Left (Left refused) => Left (ThreePhaseRefused three refused)
        Left (Right refused) => Left (RetireRankRefused four three refused)
        Right (Element ((_, finalPhase), retireLex) secondLeg) =>
          Right (MkFirstTwoPacketLegs four three sourcePhase sharedPhase finalPhase removeLex retireLex firstLeg secondLeg)
