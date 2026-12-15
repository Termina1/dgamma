module DGamma.R252R251CanonicalSelected

import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Calculus
import DGamma.R250NativeCuts
import DGamma.R250PairedInputs
import DGamma.R250PairedTape
import DGamma.R250PairedUnique
import DGamma.R251NativeCapital
import DGamma.R251NativeMappedSupports
import DGamma.R251ReadJust
import DGamma.R252OrderRoute
import DGamma.R252PlanOrderRoute
import DGamma.R252R251CanonicalQuery
import DGamma.R252R251CanonicalSuccess
import DGamma.R252SelectLegacyCanonicalRoute
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| The new selector's exact positive return, retaining its planner
||| equation and replayed trace without identifying either old tape.
public export
0 r252R251CanonicalSelected :
  (returned : (route : R252OrderRoute Nat (supportOrder (canonicalSchedule (r251NativeCapital False)))
      (map (renameBackward (currentNameBijection (endpointRenaming (fst r250PairedInputs))))
        (supportOrder (canonicalSchedule (r251NativeCapital True)))) **
    (r252PlanOrderRoute r45NameEq (supportOrder (canonicalSchedule (r251NativeCapital False)))
      (map (renameBackward (currentNameBijection (endpointRenaming (fst r250PairedInputs))))
        (supportOrder (canonicalSchedule (r251NativeCapital True)))) = Just route,
     CertifiedOperationalCanonicalPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
       (r250PairedTape False) (r250PairedTape True) (fst r250PairedInputs)
       (r251NativeCapital False) (r251NativeCapital True) r251NativeMappedSupports)) **
    r252R251CanonicalQuery = Just returned)
r252R251CanonicalSelected = r251ReadJust r252R251CanonicalQuery r252R251CanonicalSuccess
