module DGamma.L2R79AssessFirstFourPacketLegs

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R5RootCatalog
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75MixedPacketRefusal
import DGamma.L2R75PrimitivePacketLeg
import DGamma.L2R75TapePhaseEvidence
import DGamma.L2R77FirstTwoPacketLegs
import DGamma.L2R77RankedNativeLex
import DGamma.L2R77RankLexRefusal
import DGamma.L2R78FinishPairPrefix
import DGamma.L2R78FinishPrefixTrail
import DGamma.L2R78RetainedFinish
import DGamma.L2R77FirstTwoRefusal
import DGamma.L2R77AssessFirstTwoPacketLegs
import DGamma.L2R78FirstThreePacketLegs
import DGamma.L2R78FinishLegRefusal
import DGamma.L2R78ExtendFirstTwoWithFinish

import DGamma.L2R78AssessFirstThreePacketLegs
import DGamma.L2R79BeginLegRefusal
import DGamma.L2R79FirstFourPacketLegs
import DGamma.L2R79ExtendFirstThreeWithBegin

%default total
%unbound_implicits off

||| Compose the exact four checked legs. A refusal at a previous leg is
||| propagated unchanged; no reached tape is replayed to start the fourth.
export
assessFirstFourPacketLegs :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  Either (Either (Either (FirstTwoRefusal actual) (FinishLegRefusal actual)) (BeginLegRefusal actual)) (FirstFourPacketLegs actual)
assessFirstFourPacketLegs actual = case assessFirstThreePacketLegs actual of
  Left rejected => Left (Left rejected)
  Right completed => case extendFirstThreeWithBegin completed of
    Left rejected => Left (Right rejected)
    Right linked => Right linked
