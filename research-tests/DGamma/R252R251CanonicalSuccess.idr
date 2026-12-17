module DGamma.R252R251CanonicalSuccess

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedInputs
import DGamma.R250PairedTape
import DGamma.R250PairedUnique
import DGamma.R251CanonicalInnerSuccess
import DGamma.R251NativeCapital
import DGamma.R251NativeMappedSupports
import DGamma.R252CanonicalRouteSuccess
import DGamma.R252InterpretLegacyRoute
import DGamma.R252OneRouteSuccess
import DGamma.R252OrderRoute
import DGamma.R252PlanAndInterpret
import DGamma.R252PlanOrderRoute
import DGamma.R252PlannedSuccess
import DGamma.R252R251CanonicalQuery
import DGamma.R252R251MappedRoute
import DGamma.R252SelectLegacyCanonicalRoute
import Data.Either
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| Success of the newly planned canonical selector on the real capitals.
||| The planner's exact singleton and the pre-existing scalar predicate on
||| the exact native guard combine without evaluating the replay payload.
public export
0 r252R251CanonicalSuccess : isJust r252R251CanonicalQuery = True
r252R251CanonicalSuccess = r252CanonicalRouteSuccess r45Protocol r45NameEq r45KeyEq
  {left = r250PairedTape False} {right = r250PairedTape True}
  (fst r250PairedInputs) (r251NativeCapital False) (r251NativeCapital True) r251NativeMappedSupports (r250PairedUnique False)
  (r252PlannedSuccess r45Protocol r45NameEq r45KeyEq
    (supportOrder (canonicalSchedule (r251NativeCapital False)))
    (map (renameBackward (currentNameBijection (endpointRenaming (fst r250PairedInputs))))
      (supportOrder (canonicalSchedule (r251NativeCapital True))))
    (canonicalTrace (canonicalSchedule (r251NativeCapital False))) (canonicalActorBlockDecomposition (r251NativeCapital False))
    (canonicalReplayPremises (r251NativeCapital False))
    (capitalCanonicalUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
      (r251NativeCapital False) (r250PairedUnique False))
    (R252OrderNext (map (renameBackward (currentNameBijection (endpointRenaming (fst r250PairedInputs))))
      (supportOrder (canonicalSchedule (r251NativeCapital True)))) R252OrderDone) r252R251MappedRoute
    (r252OneRouteSuccess r45Protocol r45NameEq r45KeyEq
      (supportOrder (canonicalSchedule (r251NativeCapital False)))
      (map (renameBackward (currentNameBijection (endpointRenaming (fst r250PairedInputs))))
        (supportOrder (canonicalSchedule (r251NativeCapital True))))
      (canonicalTrace (canonicalSchedule (r251NativeCapital False))) (canonicalActorBlockDecomposition (r251NativeCapital False))
      (canonicalReplayPremises (r251NativeCapital False))
      (capitalCanonicalUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
        (r251NativeCapital False) (r250PairedUnique False)) r251CanonicalInnerSuccess))
