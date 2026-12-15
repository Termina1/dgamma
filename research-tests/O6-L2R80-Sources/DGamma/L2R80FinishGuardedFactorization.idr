module DGamma.L2R80FinishGuardedFactorization

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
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
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75TapePhaseEvidence
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75PacketPrimitiveFactorization
import DGamma.L2R77RankLexRefusal
import DGamma.L2R77RankedNativeLex
import DGamma.L2R79BeginPairPrefix
import DGamma.L2R79BeginPrefixTrail
import DGamma.L2R79FirstFourPacketLegs
import DGamma.L2R80RestoredYieldPhases
import DGamma.L2R80CheckYieldRank
import DGamma.L2R80SameYieldPrefixRank
import DGamma.L2R80AssembleYieldFactorization

%default total
%unbound_implicits off

||| Finish an already accepted four-leg route, with no replay trial. The
||| admitted macro provides the positive phaseScanOk of its literal restored
||| trail. Rebuild that R73 family, and return a fifth-rank refusal explicitly.
export
finishGuardedFactorization :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) ->
  (completed : FirstFourPacketLegs actual) -> Either RankLexRefusal
    (Subset (PacketPrimitiveFactorization actual admitted) (\_ =>
      (TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries)
        (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)),
       scanRootCatalog 0 (beginPrefixTrail actual (mixedCut (reachedOne completed))) =
         scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))))
finishGuardedFactorization {actual} admitted completed = case checkYieldRank (reachedOne completed) of
  Left rejected => Left rejected
  Right ranked => Right (Element (assembleYieldFactorization admitted completed ranked)
    (restoredYieldPhases actual (wholePhaseCheck (macroRestoredPhases admitted)),
     sameYieldPrefixRank actual (mixedCut (reachedOne completed))))
