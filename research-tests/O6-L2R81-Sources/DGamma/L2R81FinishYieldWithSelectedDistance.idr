module DGamma.L2R81FinishYieldWithSelectedDistance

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
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R18NativePassage
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R74NativeCatalogLex
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75CheckedMixedPacket
import DGamma.L2R75PrimitivePacketLeg
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75TapePhaseEvidence
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75PacketPrimitiveFactorization
import DGamma.L2R77RankLexRefusal
import DGamma.L2R77RankedNativeLex
import DGamma.L2R77FirstTwoPacketLegs
import DGamma.L2R78FirstThreePacketLegs
import DGamma.L2R79BeginPairPrefix
import DGamma.L2R79BeginPrefixTrail
import DGamma.L2R79FirstFourPacketLegs
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R80AssembleYieldFactorization
import DGamma.L2R80RestoredYieldPhases
import DGamma.L2R80SameYieldPrefixRank
import DGamma.L2R81SelectedRankRefusal
import DGamma.L2R81CheckYieldRankFromAdmission

%default total
%unbound_implicits off

||| Same conditional five-leg assembly, now with no selected-distance
||| refusal at the fifth check. The admitted macro, literal reached first
||| four legs and all other operational/phase checks are still required.
export
finishYieldWithSelectedDistance :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) -> (completed : FirstFourPacketLegs actual) ->
  Either (Subset RankLexRefusal (\refusal => selectedRankRefusal refusal = False))
    (Subset (PacketPrimitiveFactorization actual admitted) (\_ =>
      (TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries)
        (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)),
       scanRootCatalog 0 (beginPrefixTrail actual (mixedCut (reachedOne completed))) =
         scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))))
finishYieldWithSelectedDistance {actual} admitted completed = case checkYieldRankFromAdmission admitted completed of
  Left rejected => Left rejected
  Right ranked => Right (Element (assembleYieldFactorization admitted completed ranked)
    (restoredYieldPhases actual (wholePhaseCheck (macroRestoredPhases admitted)),
     sameYieldPrefixRank actual (mixedCut (reachedOne completed))))
