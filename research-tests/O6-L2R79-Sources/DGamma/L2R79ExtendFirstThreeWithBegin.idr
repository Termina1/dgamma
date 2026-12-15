module DGamma.L2R79ExtendFirstThreeWithBegin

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
import DGamma.L2R77CheckReachedPhases
import DGamma.L2R78TryMixedFinish
import DGamma.L2R78CheckFinishRank
import DGamma.L2R78FinishNeighbors
import DGamma.L2R78ReadFinishNeighbors
import DGamma.L2R78PlaceFinishBirths
import DGamma.L2R78ThirdPrimitiveFinishLeg
import DGamma.L2R78FirstThreePacketLegs
import DGamma.L2R78FinishLegRefusal

import DGamma.L2R79TryMixedBegin
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79OldBeginRead
import DGamma.L2R79BeginPairPrefix
import DGamma.L2R79BeginPrefixTrail
import DGamma.L2R79CheckBeginRank
import DGamma.L2R79BeginLegRefusal
import DGamma.L2R79FirstFourPacketLegs
import DGamma.L2R79PlaceBeginBirths
import DGamma.L2R79FourthPrimitiveBeginLeg

%default total
%unbound_implicits off

||| Reuse the literal returned k=2, with its R73 family and retained Finish.
||| Check k=1 independently; only successful replay, phase, and ranked
||| descent guards return the linked fourth leg.
export
extendFirstThreeWithBegin :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> FirstThreePacketLegs actual ->
  Either (BeginLegRefusal actual) (FirstFourPacketLegs actual)
extendFirstThreeWithBegin {actual} completed = case tryMixedBegin actual of
  Left rejected => Left (BeginReplayRefused rejected)
  Right (one ** retained) => case checkReachedPhases one of
    Left rejected => Left (BeginPhaseRefused one rejected)
    Right phase => case checkBeginRank (reachedTwo completed) one of
      Left rejected => Left (BeginRankRefused (reachedTwo completed) one rejected)
      Right ranked => Right (accept one retained phase ranked (oldBeginRead actual (mixedCut one) (mixedCut (reachedTwo completed))))
  where
    accept : (one : MixedPacketRead actual FZ) -> (0 right : RetainedBeginFinish (mixedCoreRest one)) ->
      TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail one) ->
      RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries)
        (mixedPacketTrail (reachedTwo completed)) (mixedPacketTrail one) root
        (length (scanRootCatalog 0 (beginPrefixTrail actual (mixedCut one)))) ->
      (0 bridge : (edge : Transition (segmentState (mixedCut one)) (segmentState (mixedCut (reachedTwo completed))) **
        (segmentRight (mixedCut one) = MoreTransitions edge (segmentRight (mixedCut (reachedTwo completed))),
         transitionAction edge = LBegin 2, transitionTag edge = LBeginTag))) -> FirstFourPacketLegs actual
    accept one right phase ranked bridge = MkFirstFourPacketLegs completed one phase ranked right
      (placeBeginBirths (reachedTwo completed) one (exactFinishReplay completed) right
        (fst bridge) (fst (snd bridge)) (fst (snd (snd bridge))))
      (fourthPrimitiveBeginLeg (reachedThree (firstTwoLegs completed)) (reachedTwo completed) one (exactFinishReplay completed) right
        (fst bridge) (fst (snd bridge)) (fst (snd (snd bridge))) ranked)
