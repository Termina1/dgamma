module DGamma.R252TripleRun

import DGamma.Calculus
import DGamma.CP3
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252InterpretLegacyRoute
import DGamma.R252OrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleReplay
import DGamma.R252TripleRoute
import DGamma.R252TripleTape
import DGamma.R252TripleUnique

%default total
%unbound_implicits off

||| Apply the full finite interpreter to the only original tape. Both the
||| failure branch and a possible exact replay result remain visible.
public export
0 r252TripleRun : Either (R252RouteRefusal r252TripleRoute)
  (R252RouteOutput Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq [0,3,1,2,4] [0,3,2,4,1]
    r252TripleTape r252TripleBlocks r252TripleReplay)
r252TripleRun = r252InterpretLegacyRoute r45Protocol r45NameEq r45KeyEq r252TripleRoute
  r252TripleTape r252TripleBlocks r252TripleReplay r252TripleUnique
