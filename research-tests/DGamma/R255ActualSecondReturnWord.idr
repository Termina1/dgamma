module DGamma.R255ActualSecondReturnWord

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253WordRuns
import DGamma.R254ActualReturnWord
import DGamma.R254FirstReturnLabelWord
import DGamma.R254LifeBy
import DGamma.R255SecondReturnCount
import DGamma.R255SecondReturnLabelSearch
import DGamma.R255SecondReturnLabelWord
import DGamma.R255SecondReturnWordMember
import Data.List.Elem

%default total
%unbound_implicits off

||| Identify the native second return's entire observation word, from its
||| own four crossings and first return. This is not a trace equality.
public export
0 r255ActualSecondReturnWord :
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
  o19ActionWord (blockSwapTrace second) = r255SecondReturnLabelWord
r255ActualSecondReturnWord first second = only (replace {p = Elem (o19ActionWord (blockSwapTrace second))}
  (trans (cong2 (r253WordRuns (r254LifeBy r45NameEq 1) (r254LifeBy r45NameEq 4))
    (r255SecondReturnCount first second) (r254ActualReturnWord first)) r255SecondReturnLabelSearch)
  (r255SecondReturnWordMember first second))
  where
    0 only : {item : Type} -> {word, expected : item} -> Elem word [expected, expected] -> word = expected
    only Here = Refl
    only (There Here) = Refl
    only (There (There later)) = void (uninhabited later)
