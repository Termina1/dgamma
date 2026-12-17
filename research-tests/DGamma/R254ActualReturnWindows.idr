module DGamma.R254ActualReturnWindows

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R254ActualReturnWord
import DGamma.R254WindowsFromReturnWord
import Data.List.Elem

%default total
%unbound_implicits off

||| Apply physical width and opening laws to the two exact blocks owned
||| by the genuine R252 first return. Their projected records stay opaque.
public export
0 r254ActualReturnWindows :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
     r252TripleTape r252TripleBlocks premises safe) ->
  (transitionCount (traceBeforeBlock (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here))))) = 11,
   actorBlockTransitionCount (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here)))) = 2,
   transitionCount (traceBeforeBlock (decomposedBlock (blockSwapBlocks first) 4 (There (There (There (There Here)))))) = 13,
   actorBlockTransitionCount (decomposedBlock (blockSwapBlocks first) 4 (There (There (There (There Here))))) = 2)
r254ActualReturnWindows first = r254WindowsFromReturnWord (blockSwapOccurrenceCorrespondence first) (r254ActualReturnWord first)
  (decomposedBlock (blockSwapBlocks first) 1 (There (There (There Here))))
  (decomposedBlock (blockSwapBlocks first) 4 (There (There (There (There Here)))))
