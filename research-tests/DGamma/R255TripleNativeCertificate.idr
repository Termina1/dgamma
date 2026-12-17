module DGamma.R255TripleNativeCertificate

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R246OperationalFinite
import DGamma.R248CheckLegacyBlocks
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleFirstQuery
import DGamma.R252TripleSecondQuery
import DGamma.R252TripleTape
import DGamma.R253SecondSwap
import DGamma.R255SecondReturnLabelWord
import DGamma.R255SelectSemanticAdjacent
import DGamma.R255TripleOriginsLegacy
import DGamma.R255TripleSemanticSecondQuery
import Data.List.Elem
import Data.Maybe

%default total
%unbound_implicits off

||| Evidence for the three-word script with the original first selector
||| and the separate semantic second selector. There is no claim of an
||| R248 two-request interpreter success: the old flag is kept distinct.
public export
record R255TripleNativeCertificate
  (premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape)
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape) where
  constructor MkR255TripleNativeCertificate
  0 firstSwap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]
  0 firstSafety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq firstSwap
    r252TripleTape r252TripleBlocks premises
  0 firstReplay : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq firstSwap
    r252TripleTape r252TripleBlocks premises firstSafety
  0 firstExact : r252TripleFirstQuery premises unique = Just (firstSwap ** firstSafety ** firstReplay)
  0 secondSafety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r253SecondSwap
    (blockSwapTrace firstReplay) (blockSwapBlocks firstReplay) (blockSwapPremises firstReplay)
  0 secondReplay : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r253SecondSwap
    (blockSwapTrace firstReplay) (blockSwapBlocks firstReplay) (blockSwapPremises firstReplay) secondSafety
  0 secondExact : r255TripleSemanticSecondQuery firstReplay unique = Just (r253SecondSwap ** secondSafety ** secondReplay)
  0 oldGuardExact : isJust (r252TripleSecondQuery firstReplay unique) = isJust (r248CheckLegacyBlocks (blockSwapBlocks firstReplay))
  0 realized : OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (ActorPermutationStep firstSwap (ActorPermutationStep r253SecondSwap ActorPermutationDone))
    r252TripleTape r252TripleBlocks premises (blockSwapTrace secondReplay)
  0 nativeCount : finiteAdjacentSwapNodeCount (r246OperationalFinite realized) = 8
  0 targetWord : o19ActionWord (blockSwapTrace secondReplay) = r255SecondReturnLabelWord
  0 externalExact : SameExternalOrchestration r45NameEq r252TripleTape (blockSwapTrace secondReplay)
  0 targetUnique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq (blockSwapTrace secondReplay)
