module DGamma.R252TripleSecondQuery

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R248SelectLegacyAdjacent
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape

%default total
%unbound_implicits off

||| Ask to move 4 before 1, using only the actual 1/2 replay's returned
||| trace, blocks, replay premises and transported unique insertions.
public export
0 r252TripleSecondQuery :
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
r252TripleSecondQuery first unique = r248SelectLegacyAdjacent r45Protocol r45NameEq r45KeyEq
  [0,3,2,1,4] [0,3,2,4,1] (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
  (blockSwapUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq first unique)
