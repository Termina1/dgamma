module DGamma.R257R251SemanticSuccess

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedInputs
import DGamma.R250PairedTape
import DGamma.R250PairedUnique
import DGamma.R251CanonicalInnerSuccess
import DGamma.R251NativeCapital
import DGamma.R251NativeMappedSupports
import DGamma.R248SelectLegacyAdjacent
import DGamma.R252OrderRoute
import DGamma.R252PlanOrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import DGamma.R252R251MappedRoute
import DGamma.R256InterpretSemanticRoute
import DGamma.R257CertifiedSemanticCanonical
import DGamma.R257LegacySingletonSemanticRight
import DGamma.R257SelectSemanticCanonicalRoute
import DGamma.R257SemanticCanonicalChoice
import DGamma.R257SemanticCanonicalWitnessSuccess
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| Use the real singleton plan and its exact semantic interpreter return on
||| the two independently obtained R251 canonical capitals.
public export
0 r257R251SemanticSuccess : isJust (r257SelectSemanticCanonicalRoute r45Protocol r45NameEq r45KeyEq
  (fst r250PairedInputs) (r251NativeCapital False) (r251NativeCapital True) r251NativeMappedSupports (r250PairedUnique False)) = True
r257R251SemanticSuccess = r257SemanticCanonicalWitnessSuccess r45Protocol r45NameEq r45KeyEq
  (fst r250PairedInputs) (r251NativeCapital False) (r251NativeCapital True) r251NativeMappedSupports (r250PairedUnique False)
  (R252OrderNext (map (renameBackward (currentNameBijection (endpointRenaming (fst r250PairedInputs))))
    (supportOrder (canonicalSchedule (r251NativeCapital True)))) R252OrderDone) r252R251MappedRoute
  (r257LegacySingletonSemanticRight r45Protocol r45NameEq r45KeyEq
    (supportOrder (canonicalSchedule (r251NativeCapital False)))
    (map (renameBackward (currentNameBijection (endpointRenaming (fst r250PairedInputs))))
      (supportOrder (canonicalSchedule (r251NativeCapital True))))
    (canonicalTrace (canonicalSchedule (r251NativeCapital False)))
    (canonicalActorBlockDecomposition (r251NativeCapital False))
    (canonicalReplayPremises (r251NativeCapital False))
    (capitalCanonicalUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
      (r251NativeCapital False) (r250PairedUnique False)) r251CanonicalInnerSuccess)
