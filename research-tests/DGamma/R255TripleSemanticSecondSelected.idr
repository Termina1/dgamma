module DGamma.R255TripleSemanticSecondSelected

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253SecondNomination
import DGamma.R253SecondSwap
import DGamma.R254ActualReturnSafety
import DGamma.R255SemanticSelectorExact
import DGamma.R255TripleOriginsLegacy
import DGamma.R255TripleSemanticSecondQuery

%default total
%unbound_implicits off

||| The second semantic query actually succeeds: its packet is made by
||| the real operational assembler at the reached indices, using the
||| checker-owned safety and the origin-derived body family.
public export
0 r255TripleSemanticSecondSelected :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {firstSwap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {firstSafety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq firstSwap
    r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq firstSwap
    r252TripleTape r252TripleBlocks premises firstSafety) ->
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape) ->
  (safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r253SecondSwap
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) **
   second : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r253SecondSwap
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) safe **
   r255TripleSemanticSecondQuery first unique = Just (r253SecondSwap ** safe ** second))
r255TripleSemanticSecondSelected first unique =
  case r254ActualReturnSafety first of
    (safe ** passed) =>
      (safe ** o19ActualOperationalBlockSwap r45NameEq r45KeyEq r45Protocol r253SecondSwap
        (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
        safe (blockSwapUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq first unique)
        (r255TripleOriginsLegacy (blockSwapOccurrenceCorrespondence first) (blockSwapBlocks first)) **
       r255SemanticSelectorExact r45Protocol r45NameEq r45KeyEq [0,3,2,1,4] [0,3,2,4,1]
        (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
        (blockSwapUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq first unique)
        (r255TripleOriginsLegacy (blockSwapOccurrenceCorrespondence first) (blockSwapBlocks first))
        r253SecondSwap safe (fst r253SecondNomination) passed)
