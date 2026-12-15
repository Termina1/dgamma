module DGamma.R255TripleSemanticTwoSelected

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleFirstQuery
import DGamma.R252TripleFirstSelected
import DGamma.R252TripleTape
import DGamma.R253SecondSwap
import DGamma.R255SelectSemanticAdjacent
import DGamma.R255TripleOriginsLegacy
import DGamma.R255TripleSemanticSecondQuery
import DGamma.R255TripleSemanticSecondSelected

%default total
%unbound_implicits off

||| First select with the original R252 query, then use the semantic
||| selector on that very packet. Keep both selector equations, not an
||| equality between independently constructed tapes or an R248 route.
public export
0 r255TripleSemanticTwoSelected :
  (premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape) ->
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape) ->
  (swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4] **
   firstSafe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises **
   first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises firstSafe **
   secondSafe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r253SecondSwap
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) **
   second : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r253SecondSwap
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) secondSafe **
   (r252TripleFirstQuery premises unique = Just (swap ** firstSafe ** first),
    r255TripleSemanticSecondQuery first unique = Just (r253SecondSwap ** secondSafe ** second)))
r255TripleSemanticTwoSelected premises unique =
  case r252TripleFirstSelected premises unique of
    ((swap ** firstSafe ** first) ** exactFirst) =>
      case r255TripleSemanticSecondSelected first unique of
        (secondSafe ** second ** exactSecond) =>
          (swap ** firstSafe ** first ** secondSafe ** second ** (exactFirst, exactSecond))
