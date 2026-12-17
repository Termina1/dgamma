module DGamma.R254FirstReturnCount

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R254SelectedSourceWidths

%default total
%unbound_implicits off

||| Native crossing count equals the actual product, so this first step
||| has four adjacent nodes. Neither replay payload nor membership reduces.
public export
0 r254FirstReturnCount :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises safe) ->
  finiteAdjacentSwapNodeCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation first)) = 4
r254FirstReturnCount {safe} first = trans (finiteCount (nonEmptyBlockDerivation (blockSwapWholeDerivation first)))
  (trans (blockCrossingNodeCountExact (blockSwapWholeDerivation first))
    (cong2 (*) (fst (r254SelectedSourceWidths safe)) (snd (r254SelectedSourceWidths safe))))
  where
    0 finiteCount : {last : SystemState Nat R45Key R45Value Unit String} -> {tape : Transitions (r250Cut 0) last} ->
      (chain : NonEmptyFiniteAdjacentSwapDerivation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
        r252TripleTape tape) ->
      finiteAdjacentSwapNodeCount (nonEmptyToFiniteAdjacentSwapDerivation chain) = nonEmptyAdjacentSwapNodeCount chain
    finiteCount (NonEmptyAdjacentSwap _ _ _ _ _ _ _ _ _ _) = Refl
