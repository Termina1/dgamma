module DGamma.R254FirstCrossingClassifications

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R254ClassifyCrossings
import DGamma.R254CrossingClassifications
import Data.List.Elem
import Data.Nat

%default total
%unbound_implicits off

||| First-return adapter: use the actual whole derivation's labels and its
||| own every-crossing bound, with no recognition of the returned blocks.
public export
0 r254FirstCrossingClassifications :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises safe) ->
  R254CrossingClassifications (blockCrossingLabels (blockSwapWholeDerivation first))
r254FirstCrossingClassifications first = r254ClassifyCrossings
  (blockCrossingLabels (blockSwapWholeDerivation first)) (everyCrossingUsesSelectedBlocks (blockSwapWholeDerivation first))
