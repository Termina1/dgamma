module DGamma.L2R78AssessFirstThreePacketLegs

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

%default total
%unbound_implicits off

||| Conditioned composition: use the existing Remove/Retire assessment,
||| then attempt the third leg without redoing either of its reached tapes.
export
assessFirstThreePacketLegs :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  Either (Either (FirstTwoRefusal actual) (FinishLegRefusal actual)) (FirstThreePacketLegs actual)
assessFirstThreePacketLegs actual = case assessFirstTwoPacketLegs actual of
  Left rejected => Left (Left rejected)
  Right completed => case extendFirstTwoWithFinish completed of
    Left rejected => Left (Right rejected)
    Right linked => Right linked
