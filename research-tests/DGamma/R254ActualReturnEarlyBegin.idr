module DGamma.R254ActualReturnEarlyBegin

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R254ActualReturnFreshFour
import DGamma.R254AlignedBeforeBlock
import DGamma.R254BeginFreshFour
import Data.List.Elem

%default total
%unbound_implicits off

||| Produce the actual checked Root4 Begin at the earlier cut of the first
||| return. Well-formedness is inherited through that same cut's alignment.
public export
0 r254ActualReturnEarlyBegin :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises safe) ->
  CheckedEarlyApplication Nat R45Key Unit String R45Value r45NameEq r45KeyEq
    (blockPreStart (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here))))) (LBegin 4) LBeginTag
r254ActualReturnEarlyBegin first = r254BeginFreshFour
  (blockPreStart (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here)))))
  (alignedTraceWellFormedEnd r45NameEq r45KeyEq
    (traceBeforeBlock (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here)))))
    (r254AlignedBeforeBlock (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here))))
      (replayAligned (blockSwapPremises first))) (replayInitialWellFormed (blockSwapPremises first)))
  (r254ActualReturnFreshFour first)
