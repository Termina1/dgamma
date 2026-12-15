module DGamma.R257TriplePlannedRouteExact

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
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
import DGamma.R257TriplePlannedSelected
import Data.Maybe

%default total
%unbound_implicits off

||| The released packet used exactly the historical two-request plan.
public export
0 r257TriplePlannedRouteExact : fst (fst r257TriplePlannedSelected) = r252TripleRoute
r257TriplePlannedRouteExact = justInjective (trans (sym (fst (snd (snd (fst r257TriplePlannedSelected))))) r252TriplePlanned)
