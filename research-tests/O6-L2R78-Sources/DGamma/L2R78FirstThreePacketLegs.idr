module DGamma.L2R78FirstThreePacketLegs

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
import DGamma.L2R78FinishCatalogPlacement

%default total
%unbound_implicits off

||| The first two legs keep their exact k=3 tape and phase family. The
||| third ends on one returned k=2 replay with its own phases and rank
||| witness. No other order or phase family is substituted for either.
public export
record FirstThreePacketLegs
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String}
  {run : Transitions first oldEnd} {root : Nat} {comp : Component Bool (\_ => Unit) Unit String}
  (actual : RestoredPassage run root comp newEnd) where
  constructor MkFirstThreePacketLegs
  firstTwoLegs : FirstTwoPacketLegs actual
  reachedTwo : MixedPacketRead actual (FS FZ)
  twoPhase : TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail reachedTwo)
  finishRank : RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries)
    (mixedPacketTrail (reachedThree firstTwoLegs)) (mixedPacketTrail reachedTwo) root
    (length (scanRootCatalog 0 (finishPrefixTrail actual (mixedCut reachedTwo))))
  0 exactFinishReplay : RetainedFinish (mixedCoreRest reachedTwo)
  0 finishPhysicalPlacement : FinishCatalogPlacement (reachedThree firstTwoLegs) reachedTwo
  0 thirdFinish : PrimitivePacketLeg (mixedPacketTrail (reachedThree firstTwoLegs)) (mixedPacketTrail reachedTwo) root comp (LAdvance 2)
    (transitionCount (passagePrefix (reachedPassage actual)) + 2)
