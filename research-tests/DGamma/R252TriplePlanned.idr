module DGamma.R252TriplePlanned

import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R252AppendRoute
import DGamma.R252BringToFront
import DGamma.R252OrderRoute
import DGamma.R252PlanOrderRoute
import DGamma.R252PrefixRoute
import DGamma.R252TripleRoute
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The producer nominates both distinct moves for the B words. This
||| establishes the exact request, not the failed-to-observe second gate.
public export
0 r252TriplePlanned : r252PlanOrderRoute r45NameEq [0,3,1,2,4] [0,3,2,4,1] = Just r252TripleRoute
r252TriplePlanned = Refl
