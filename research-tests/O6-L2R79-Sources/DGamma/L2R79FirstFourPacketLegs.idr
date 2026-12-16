module DGamma.L2R79FirstFourPacketLegs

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

import DGamma.L2R78FirstThreePacketLegs
import DGamma.L2R79BeginPairPrefix
import DGamma.L2R79BeginPrefixTrail
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79BeginCatalogPlacement

%default total
%unbound_implicits off

||| The fourth leg starts at the exact k=2 output of the third, with its
||| retained Finish and phase family, and adds the checked k=1 tape.
public export
record FirstFourPacketLegs
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String}
  {run : Transitions first oldEnd} {root : Nat} {comp : Component Bool (\_ => Unit) Unit String}
  (actual : RestoredPassage run root comp newEnd) where
  constructor MkFirstFourPacketLegs
  firstThreeLegs : FirstThreePacketLegs actual
  reachedOne : MixedPacketRead actual FZ
  onePhase : TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail reachedOne)
  beginRank : RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries)
    (mixedPacketTrail (reachedTwo firstThreeLegs)) (mixedPacketTrail reachedOne) root
    (length (scanRootCatalog 0 (beginPrefixTrail actual (mixedCut reachedOne))))
  0 exactBeginReplay : RetainedBeginFinish (mixedCoreRest reachedOne)
  0 beginPhysicalPlacement : BeginCatalogPlacement (reachedTwo firstThreeLegs) reachedOne
  0 fourthBegin : PrimitivePacketLeg (mixedPacketTrail (reachedTwo firstThreeLegs)) (mixedPacketTrail reachedOne) root comp (LBegin 2)
    (transitionCount (passagePrefix (reachedPassage actual)) + 1)
