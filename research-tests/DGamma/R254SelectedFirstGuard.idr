module DGamma.R254SelectedFirstGuard

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R248CheckSwapSafety
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleFirstQuery
import DGamma.R252TripleFirstSelected
import DGamma.R252TripleTape
import DGamma.R253SecondSwap
import DGamma.R254ActualReturnSafety
import DGamma.R254ActualReturnWord
import DGamma.R254FirstReturnLabelWord
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Pin the R252-selected first return itself, its checked physical word,
||| and the actual positive second safety guard on that same data. The
||| old grammar and second operational result are intentionally not run here.
public export
0 r254SelectedFirstGuard :
  (premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape) ->
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape) ->
  (swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4] **
   safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
     r252TripleTape r252TripleBlocks premises **
   first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
     r252TripleTape r252TripleBlocks premises safe **
   (r252TripleFirstQuery premises unique = Just (swap ** safe ** first),
    o19ActionWord (blockSwapTrace first) = r254FirstReturnLabelWord,
    isJust (r248CheckSwapSafety r45NameEq r45KeyEq r253SecondSwap (blockSwapBlocks first) (blockSwapPremises first)) = True))
r254SelectedFirstGuard premises unique =
  case r252TripleFirstSelected premises unique of
    ((swap ** safe ** first) ** seen) =>
      case r254ActualReturnSafety first of
        (secondSafe ** passed) => (swap ** safe ** first ** (seen, r254ActualReturnWord first, cong isJust passed))
