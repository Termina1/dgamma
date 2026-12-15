module DGamma.R257TripleEligible

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R248CheckSwapSafety
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R248SelectLegacyAdjacent
import DGamma.R250NativeCuts
import DGamma.R252OrderRoute
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleFirstQuery
import DGamma.R252TripleFirstSuccess
import DGamma.R252TripleRoute
import DGamma.R252TripleTape
import DGamma.R255TripleOriginsLegacy
import DGamma.R256LegacyObstruction
import DGamma.R256ReadLegacyGuards
import DGamma.R256SelectSemanticAdjacent
import DGamma.R256SelectionFailure
import DGamma.R257RouteEligibility
import DGamma.R257TripleSecondEligible
import Data.List.Elem
import Data.Maybe

%default total
%unbound_implicits off

||| Exercise the sufficient criterion on the original R252 two requests.
||| The second evidence is constructed under the criterion's own selection.
public export
0 r257TripleEligible :
  (premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape) ->
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape) ->
  R257RouteEligibility r45Protocol r45NameEq r45KeyEq r252TripleRoute r252TripleTape r252TripleBlocks premises unique
r257TripleEligible premises unique =
  case r256ReadLegacyGuards r45Protocol r45NameEq r45KeyEq [0,3,1,2,4] [0,3,2,1,4]
      r252TripleTape r252TripleBlocks premises unique (r252TripleFirstSuccess premises unique) of
    (swap ** safety ** (nominated, passed)) => R257EligibleStep swap safety nominated passed
      (r255TripleOriginsLegacy (identityActionRegistrationReplayCorrespondence r252TripleTape) r252TripleBlocks)
      (\first, chosen => r257TripleSecondEligible first unique)
