module DGamma.R257TriplePlannedSelected

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R251ReadJust
import DGamma.R252OrderRoute
import DGamma.R252PlanOrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TriplePlanned
import DGamma.R252TripleReplay
import DGamma.R252TripleRoute
import DGamma.R252TripleTape
import DGamma.R252TripleUnique
import DGamma.R256InterpretSemanticRoute
import DGamma.R257PlanSemanticRoute
import DGamma.R257PlannedEligibility
import DGamma.R257TripleEligible
import Data.Maybe

%default total
%unbound_implicits off

||| Close the real plan-and-execute query, with both equations on the
||| actual R252 original. This is native success, not mapped capital.
public export
0 r257TriplePlannedSelected :
  (returned :
    (route : R252OrderRoute Nat [0,3,1,2,4] [0,3,2,4,1] **
     output : R252RouteOutput Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq [0,3,1,2,4] [0,3,2,4,1]
       r252TripleTape r252TripleBlocks r252TripleReplay **
     (r252PlanOrderRoute r45NameEq [0,3,1,2,4] [0,3,2,4,1] = Just route,
      r256InterpretSemanticRoute r45Protocol r45NameEq r45KeyEq route r252TripleTape r252TripleBlocks r252TripleReplay r252TripleUnique = Right output)) **
   r257PlanSemanticRoute r45Protocol r45NameEq r45KeyEq [0,3,1,2,4] [0,3,2,4,1]
     r252TripleTape r252TripleBlocks r252TripleReplay r252TripleUnique = Just returned)
r257TriplePlannedSelected = r251ReadJust
  (r257PlanSemanticRoute r45Protocol r45NameEq r45KeyEq [0,3,1,2,4] [0,3,2,4,1]
    r252TripleTape r252TripleBlocks r252TripleReplay r252TripleUnique)
  (r257PlannedEligibility r45Protocol r45NameEq r45KeyEq [0,3,1,2,4] [0,3,2,4,1]
    r252TripleTape r252TripleBlocks r252TripleReplay r252TripleUnique r252TripleRoute r252TriplePlanned
    (r257TripleEligible r252TripleReplay r252TripleUnique))
