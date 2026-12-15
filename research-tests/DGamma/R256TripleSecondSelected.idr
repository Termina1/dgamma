module DGamma.R256TripleSecondSelected

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253SecondNomination
import DGamma.R253SecondSwap
import DGamma.R254ActualReturnSafety
import DGamma.R255TripleOriginsLegacy
import DGamma.R256LegacyObstruction
import DGamma.R256ReadSemanticSelected
import DGamma.R256SelectionFailure
import DGamma.R256SelectSemanticAdjacent
import Data.List.Elem

%default total
%unbound_implicits off

||| Inspect the actual first return again, proving non-refusal from its own
||| origin map and native safety. Do not equate any selector's body families.
public export
0 r256TripleSecondSelected :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap r252TripleTape r252TripleBlocks premises safety) ->
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape) ->
  (safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r253SecondSwap
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) **
    step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r253SecondSwap
      (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) safe **
    r256SelectSemanticAdjacent r45Protocol r45NameEq r45KeyEq [0,3,2,1,4] [0,3,2,4,1]
      (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
      (blockSwapUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq first unique) =
        Right (r253SecondSwap ** safe ** step))
r256TripleSecondSelected first unique = case r254ActualReturnSafety first of
  (safe ** passed) =>
    case r256ReadSemanticSelected r45Protocol r45NameEq r45KeyEq [0,3,2,1,4] [0,3,2,4,1]
      (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
      (blockSwapUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq first unique)
      r253SecondSwap safe (fst r253SecondNomination) passed
      (r255TripleOriginsLegacy (blockSwapOccurrenceCorrespondence first) (blockSwapBlocks first)) of
      (step ** selected) => (safe ** step ** selected)
