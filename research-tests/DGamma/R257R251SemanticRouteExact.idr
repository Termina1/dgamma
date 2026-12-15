module DGamma.R257R251SemanticRouteExact

import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedInputs
import DGamma.R250PairedTape
import DGamma.R250PairedUnique
import DGamma.R251NativeCapital
import DGamma.R251NativeMappedSupports
import DGamma.R252OrderRoute
import DGamma.R252PlanOrderRoute
import DGamma.R252R251MappedRoute
import DGamma.R257CertifiedSemanticCanonical
import DGamma.R257R251SemanticSelected
import DGamma.R257SelectSemanticCanonicalRoute
import DGamma.R257SemanticCanonicalChoice
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| The actual returned route is the planner's genuine singleton, not just
||| a certificate with the desired final support word.
public export
0 r257R251SemanticRouteExact : semanticCanonicalRoute (fst (fst r257R251SemanticSelected)) =
  R252OrderNext (map (renameBackward (currentNameBijection (endpointRenaming (fst r250PairedInputs))))
    (supportOrder (canonicalSchedule (r251NativeCapital True)))) R252OrderDone
r257R251SemanticRouteExact = justInjective
  (trans (sym (semanticPlannerExact (fst (fst r257R251SemanticSelected)))) r252R251MappedRoute)
