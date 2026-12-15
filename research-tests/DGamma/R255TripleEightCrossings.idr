module DGamma.R255TripleEightCrossings

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R246OperationalFinite
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R254FirstReturnCount
import DGamma.R255SecondReturnCount
import DGamma.R255TwoReplayOperational

%default total
%unbound_implicits off

||| The finite projection of the two realized order steps has eight
||| crossings: addition on real finite spines, not trace normalization.
public export
0 r255TripleEightCrossings :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {firstSwap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {firstSafe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq firstSwap
    r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq firstSwap
    r252TripleTape r252TripleBlocks premises firstSafe) ->
  {swap : AdjacentActorOrderSwap Nat [0,3,2,1,4] [0,3,2,4,1]} ->
  {safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)} ->
  (second : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) safe) ->
  finiteAdjacentSwapNodeCount (r246OperationalFinite (r255TwoReplayOperational first second)) = 8
r255TripleEightCrossings first second =
  trans (o19AppendFiniteCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation first))
    (o19AppendFinite (wholeBlockFiniteDerivation (blockSwapWholeDerivation second)) FiniteAdjacentSwapDone))
    (cong2 (+) (r254FirstReturnCount first)
      (trans (o19AppendFiniteCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation second)) FiniteAdjacentSwapDone)
        (cong (+ 0) (r255SecondReturnCount first second))))
