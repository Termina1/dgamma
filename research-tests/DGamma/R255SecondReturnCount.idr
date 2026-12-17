module DGamma.R255SecondReturnCount

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R255SelectedSecondWidths
import DGamma.R255WholeFiniteCount

%default total
%unbound_implicits off

||| Every native second replay on the real first return accounts for
||| four adjacent crossings, computed from its two exact source widths.
public export
0 r255SecondReturnCount :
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
  finiteAdjacentSwapNodeCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation second)) = 4
r255SecondReturnCount first {safe} second = trans (r255WholeFiniteCount (blockSwapWholeDerivation second))
  (cong2 (*) (fst (r255SelectedSecondWidths first safe)) (snd (r255SelectedSecondWidths first safe)))
