module DGamma.R254ActualReturnWord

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
import DGamma.R254FirstReturnCount
import DGamma.R254FirstReturnLabelSearch
import DGamma.R254FirstReturnLabelWord
import DGamma.R254FirstReturnWordMember
import DGamma.R254LifeBy
import Data.List.Elem

%default total
%unbound_implicits off

||| Identify the word of the genuine first return by its native crossing
||| count and policy membership. No returned decomposition is normalized.
public export
0 r254ActualReturnWord :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises safe) ->
  o19ActionWord (blockSwapTrace first) = r254FirstReturnLabelWord
r254ActualReturnWord first = only (replace {p = Elem (o19ActionWord (blockSwapTrace first))}
  (trans (cong (\count => r253WordRuns (r254LifeBy r45NameEq 1) (r254LifeBy r45NameEq 2) count
    (o19ActionWord r252TripleTape)) (r254FirstReturnCount first)) r254FirstReturnLabelSearch)
  (r254FirstReturnWordMember first))
  where
    0 only : {item : Type} -> {word, expected : item} -> Elem word [expected, expected] -> word = expected
    only Here = Refl
    only (There Here) = Refl
    only (There (There later)) = void (uninhabited later)
