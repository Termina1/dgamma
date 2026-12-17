module DGamma.L2R78ExtendFirstTwoWithFinish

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

%default total
%unbound_implicits off

||| Reuse the literal returned k=3 tape, with its R73 family. Only after
||| a successful k=2 replay, independent phase check and real ranked test
||| is there a third leg on that exact returned tape.
export
extendFirstTwoWithFinish :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> FirstTwoPacketLegs actual ->
  Either (FinishLegRefusal actual) (FirstThreePacketLegs actual)
extendFirstTwoWithFinish {actual} completed = case tryMixedFinish actual of
  Left rejected => Left (FinishReplayRefused rejected)
  Right (two ** retained) => case checkReachedPhases two of
    Left rejected => Left (FinishPhaseRefused two rejected)
    Right phase => case checkFinishRank (reachedThree completed) two of
      Left rejected => Left (FinishRankRefused (reachedThree completed) two rejected)
      Right ranked => Right (accept two retained phase ranked (readFinishNeighbors (reachedThree completed) two))
  where
    accept : (two : MixedPacketRead actual (FS FZ)) -> (0 retained : RetainedFinish (mixedCoreRest two)) ->
      TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail two) ->
      RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries)
        (mixedPacketTrail (reachedThree completed)) (mixedPacketTrail two) root
        (length (scanRootCatalog 0 (finishPrefixTrail actual (mixedCut two)))) ->
      (0 neighbors : FinishNeighbors (reachedThree completed) two) -> FirstThreePacketLegs actual
    accept two retained phase ranked neighbors = MkFirstThreePacketLegs completed two phase ranked retained
      (placeFinishBirths neighbors) (thirdPrimitiveFinishLeg neighbors retained ranked)
