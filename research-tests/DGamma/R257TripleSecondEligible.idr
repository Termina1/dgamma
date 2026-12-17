module DGamma.R257TripleSecondEligible

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R248CheckSwapSafety
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R250NativeCuts
import DGamma.R252OrderRoute
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253SecondNomination
import DGamma.R253SecondSwap
import DGamma.R254ActualReturnSafety
import DGamma.R255TripleOriginsLegacy
import DGamma.R256LegacyObstruction
import DGamma.R256SelectSemanticAdjacent
import DGamma.R256SelectionFailure
import DGamma.R257RouteEligibility
import Data.List.Elem

%default total
%unbound_implicits off

||| Prove the second request's local eligibility on the real first packet
||| supplied by the criterion, independent of any previous selector result.
public export
0 r257TripleSecondEligible :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap r252TripleTape r252TripleBlocks premises safety) ->
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape) ->
  R257RouteEligibility r45Protocol r45NameEq r45KeyEq (R252OrderNext [0,3,2,4,1] R252OrderDone)
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
    (blockSwapUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq first unique)
r257TripleSecondEligible first unique = case r254ActualReturnSafety first of
  (safe ** passed) => R257EligibleStep r253SecondSwap safe (fst r253SecondNomination) passed
    (r255TripleOriginsLegacy (blockSwapOccurrenceCorrespondence first) (blockSwapBlocks first))
    (\step, selected => R257EligibleDone)
