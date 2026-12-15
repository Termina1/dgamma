module DGamma.R254ActualReturnContact

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R251BlockExclusiveOffset
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R254ActualReturnWindows
import Data.List.Elem

%default total
%unbound_implicits off

||| The authentic Root1 exclusive end contacts the actual Root4 opening.
public export
0 r254ActualReturnContact :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
     r252TripleTape r252TripleBlocks premises safe) ->
  transitionCount (prefixThroughBlock (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here))))) =
  transitionCount (traceBeforeBlock (decomposedBlock (blockSwapBlocks first) 4 (There (There (There (There Here))))))
r254ActualReturnContact first = case r254ActualReturnWindows first of
  (startOne, widthOne, startFour, widthFour) =>
    trans (r251BlockExclusiveOffset (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here)))))
      (trans (cong2 (+) startOne widthOne) (sym startFour))
