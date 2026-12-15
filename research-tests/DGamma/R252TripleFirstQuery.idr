module DGamma.R252TripleFirstQuery

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R248SelectLegacyAdjacent
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape

%default total
%unbound_implicits off

||| The actual first legacy query, factored without evaluating its gates.
public export
0 r252TripleFirstQuery :
  (premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape) ->
  UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape ->
  Maybe (swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4] **
    safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
      r252TripleTape r252TripleBlocks premises **
    OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
      r252TripleTape r252TripleBlocks premises safety)
r252TripleFirstQuery premises unique = r248SelectLegacyAdjacent r45Protocol r45NameEq r45KeyEq
  [0,3,1,2,4] [0,3,2,1,4] r252TripleTape r252TripleBlocks premises unique
