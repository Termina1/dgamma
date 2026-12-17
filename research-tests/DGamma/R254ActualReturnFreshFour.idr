module DGamma.R254ActualReturnFreshFour

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253BirthFound
import DGamma.R254ActualReturnWindows
import DGamma.R254ActualReturnWord
import DGamma.R254AlignedBeforeBlock
import DGamma.R254FirstReturnLabelWord
import DGamma.R254PreOneWord
import DGamma.R254RootFourAtPrefix
import DGamma.R254RootFourBirthFrame
import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| Root4 is genuinely fresh at the earlier cut of the first return:
||| follow its actual birth at eight and only the ensuing Root2 lifetime.
public export
0 r254ActualReturnFreshFour :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises safe) ->
  lookupFiber {name = Nat} {key = R45Key} {value = R45Value} {world = Unit} {error = String} @{r45NameEq} 4
    (registry (blockPreStart (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here)))))) =
  Just (freshFiber r45Child Root)
r254ActualReturnFreshFour first =
  observe (traceBeforeBlock (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here)))))
    (r254AlignedBeforeBlock (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here))))
      (replayAligned (blockSwapPremises first)))
    (r254PreOneWord (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here))))
      (fst (r254ActualReturnWindows first)) (r254ActualReturnWord first))
  where
    0 observe : {early : SystemState Nat R45Key R45Value Unit String} -> (native : Transitions (r250Cut 0) early) ->
      AlignedTransitions Nat R45Key Unit String R45Value r45NameEq r45KeyEq native ->
      o19ActionWord native = take 8 r254FirstReturnLabelWord ++ [OInsert 4 Root r45Child, LBegin 2, LAdvance 2] ->
      lookupFiber {name = Nat} {key = R45Key} {value = R45Value} {world = Unit} {error = String} @{r45NameEq} 4 (registry early) =
        Just (freshFiber r45Child Root)
    observe native aligned prefixWord = case r254RootFourAtPrefix native prefixWord of
      (birth ** (_, suffixWord)) => trans (sym (r254RootFourBirthFrame native aligned birth suffixWord))
        (r253BirthFound r45NameEq r45KeyEq native aligned birth)
