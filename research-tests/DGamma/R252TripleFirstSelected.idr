module DGamma.R252TripleFirstSelected

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R251ReadJust
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleFirstQuery
import DGamma.R252TripleFirstSuccess
import DGamma.R252TripleTape
import Data.Maybe

%default total
%unbound_implicits off

||| Read back the successful first selector call with its exact Just
||| equation; no new run or recomputation of the scalar check is needed.
public export
0 r252TripleFirstSelected :
  (premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape) ->
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape) ->
  (selected : (swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4] **
    safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
      r252TripleTape r252TripleBlocks premises **
    OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
      r252TripleTape r252TripleBlocks premises safety) **
    r252TripleFirstQuery premises unique = Just selected)
r252TripleFirstSelected premises unique = r251ReadJust (r252TripleFirstQuery premises unique)
  (r252TripleFirstSuccess premises unique)
