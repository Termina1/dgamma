module DGamma.R254SecondGuardEquivalence

import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R248CheckLegacyBlocks
import DGamma.R248CheckSwapSafety
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R248SelectLegacyAdjacent
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleSecondQuery
import DGamma.R252TripleTape
import DGamma.R253SecondNomination
import DGamma.R253SecondSwap
import DGamma.R253SelectorExact
import DGamma.R253SelectorSyntaxRefuses
import DGamma.R254ActualReturnSafety
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| On the genuine first return the second native selector's outer branch
||| is exactly the old syntax branch: nomination and safety already pass.
||| This does not claim that the old syntax actually accepts the fixture.
public export
0 r254SecondGuardEquivalence :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises safe) ->
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape) ->
  isJust (r252TripleSecondQuery first unique) = isJust (r248CheckLegacyBlocks (blockSwapBlocks first))
r254SecondGuardEquivalence first unique = inspect (r254ActualReturnSafety first) (r248CheckLegacyBlocks (blockSwapBlocks first)) Refl
  where
    0 inspect :
      (secondSafe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r253SecondSwap
         (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) **
       r248CheckSwapSafety r45NameEq r45KeyEq r253SecondSwap (blockSwapBlocks first) (blockSwapPremises first) = Just secondSafe) ->
      (observed : Maybe ((actor : Nat) -> (member : Elem actor [0,3,2,1,4]) -> LegacyActorOnly actor
        (blockBody (decomposedBlock (blockSwapBlocks first) actor member)))) ->
      r248CheckLegacyBlocks (blockSwapBlocks first) = observed -> isJust (r252TripleSecondQuery first unique) = isJust observed
    inspect (secondSafe ** passed) Nothing exact = cong isJust
      (r253SelectorSyntaxRefuses r45Protocol r45NameEq r45KeyEq [0,3,2,1,4] [0,3,2,4,1]
        (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
        (blockSwapUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq first unique) exact)
    inspect (secondSafe ** passed) (Just legacy) exact = cong isJust
      (r253SelectorExact r45Protocol r45NameEq r45KeyEq [0,3,2,1,4] [0,3,2,4,1]
        (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
        (blockSwapUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq first unique)
        r253SecondSwap secondSafe legacy (fst r253SecondNomination) passed exact)
