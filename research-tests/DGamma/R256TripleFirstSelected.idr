module DGamma.R256TripleFirstSelected

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R248SelectLegacyAdjacent
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleFirstQuery
import DGamma.R252TripleFirstSuccess
import DGamma.R252TripleTape
import DGamma.R255TripleOriginsLegacy
import DGamma.R256LegacyObstruction
import DGamma.R256ReadLegacyGuards
import DGamma.R256ReadSemanticSelected
import DGamma.R256SelectionFailure
import DGamma.R256SelectSemanticAdjacent
import Data.List.Elem
import Data.Maybe

%default total
%unbound_implicits off

||| Use the established original nomination and safety observations, not the
||| historical returned tape. The new selector observes its own first roster.
public export
0 r256TripleFirstSelected :
  (premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape) ->
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape) ->
  (swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4] **
    safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap r252TripleTape r252TripleBlocks premises **
    step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap r252TripleTape r252TripleBlocks premises safety **
    r256SelectSemanticAdjacent r45Protocol r45NameEq r45KeyEq [0,3,1,2,4] [0,3,2,1,4] r252TripleTape r252TripleBlocks premises unique =
      Right (swap ** safety ** step))
r256TripleFirstSelected premises unique =
  case r256ReadLegacyGuards r45Protocol r45NameEq r45KeyEq [0,3,1,2,4] [0,3,2,1,4] r252TripleTape r252TripleBlocks premises unique
      (r252TripleFirstSuccess premises unique) of
    (swap ** safety ** (nominated, passed)) =>
      case r256ReadSemanticSelected r45Protocol r45NameEq r45KeyEq [0,3,1,2,4] [0,3,2,1,4] r252TripleTape r252TripleBlocks premises unique
        swap safety nominated passed
          (r255TripleOriginsLegacy (identityActionRegistrationReplayCorrespondence r252TripleTape) r252TripleBlocks) of
        (step ** selected) => (swap ** safety ** step ** selected)
