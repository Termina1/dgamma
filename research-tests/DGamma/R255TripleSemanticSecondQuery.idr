module DGamma.R255TripleSemanticSecondQuery

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R255SelectSemanticAdjacent
import DGamma.R255TripleOriginsLegacy

%default total
%unbound_implicits off

||| Move 4 before 1 using the actual first replay's tape, origins, blocks,
||| invariant bundle and transported uniqueness. This is a query to the
||| separate semantic-legacy selector, not to the old syntax gate.
public export
0 r255TripleSemanticSecondQuery :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {firstSwap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {firstSafety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq firstSwap
    r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq firstSwap
    r252TripleTape r252TripleBlocks premises firstSafety) ->
  UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape ->
  Maybe (swap : AdjacentActorOrderSwap Nat [0,3,2,1,4] [0,3,2,4,1] **
    safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
      (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) **
    OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
      (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) safety)
r255TripleSemanticSecondQuery first unique =
  r255SelectSemanticAdjacent r45Protocol r45NameEq r45KeyEq [0,3,2,1,4] [0,3,2,4,1]
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
    (blockSwapUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq first unique)
    (r255TripleOriginsLegacy (blockSwapOccurrenceCorrespondence first) (blockSwapBlocks first))
