module DGamma.R257R251SemanticRequested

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
import DGamma.R252RequestedCertificate
import DGamma.R252PlanOrderRoute
import DGamma.R252R251MappedRoute
import DGamma.R257CertifiedSemanticCanonical
import DGamma.R257LinkedCanonicalRequests
import DGamma.R257R251SemanticOperational
import DGamma.R257R251SemanticRouteExact
import DGamma.R257R251SemanticSelected
import DGamma.R257SelectSemanticCanonicalRoute
import DGamma.R257SemanticCanonicalChoice
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| The exact singleton word occurs in the actual operational certificate.
public export
0 r257R251SemanticRequested : R252RequestedCertificate
  (R252OrderNext (map (renameBackward (currentNameBijection (endpointRenaming (fst r250PairedInputs))))
    (supportOrder (canonicalSchedule (r251NativeCapital True)))) R252OrderDone)
  (selectedActorPermutation r257R251SemanticOperational)
r257R251SemanticRequested = replace {p = \route => R252RequestedCertificate route (selectedActorPermutation r257R251SemanticOperational)}
  r257R251SemanticRouteExact
  (r257LinkedCanonicalRequests r251NativeMappedSupports (fst (fst r257R251SemanticSelected))
    r257R251SemanticOperational (snd (snd (fst r257R251SemanticSelected))))
