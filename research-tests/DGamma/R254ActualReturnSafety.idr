module DGamma.R254ActualReturnSafety

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R248CheckSwapSafety
import DGamma.R250NativeCuts
import DGamma.R251ReadJust
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253ReachedSafety
import DGamma.R253SecondSwap
import DGamma.R254ActualReturnContact
import DGamma.R254ActualReturnEarlyBegin
import Data.Maybe

%default total
%unbound_implicits off

||| Produce the exact positive native safety guard at the 1/4 boundary.
||| No condition about the old grammar is needed for this result.
public export
0 r254ActualReturnSafety :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
     r252TripleTape r252TripleBlocks premises safe) ->
  (secondSafe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r253SecondSwap
      (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) **
    r248CheckSwapSafety r45NameEq r45KeyEq r253SecondSwap (blockSwapBlocks first) (blockSwapPremises first) = Just secondSafe)
r254ActualReturnSafety first = r251ReadJust
  (r248CheckSwapSafety r45NameEq r45KeyEq r253SecondSwap (blockSwapBlocks first) (blockSwapPremises first))
  (r253ReachedSafety (blockSwapBlocks first) (blockSwapPremises first) (blockSwapOccurrenceCorrespondence first)
    (r254ActualReturnContact first) (r254ActualReturnEarlyBegin first))
