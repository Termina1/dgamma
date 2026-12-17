module DGamma.R252R251CanonicalQuery

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedInputs
import DGamma.R250PairedTape
import DGamma.R250PairedUnique
import DGamma.R251NativeCapital
import DGamma.R251NativeMappedSupports
import DGamma.R252OrderRoute
import DGamma.R252PlanOrderRoute
import DGamma.R252SelectLegacyCanonicalRoute
import Data.List

%default total
%unbound_implicits off

||| Apply the new producer to both authentic R251 canonical capitals.
||| The call takes neither the old selector output nor a route argument.
public export
0 r252R251CanonicalQuery :
  Maybe (route : R252OrderRoute Nat (supportOrder (canonicalSchedule (r251NativeCapital False)))
      (map (renameBackward (currentNameBijection (endpointRenaming (fst r250PairedInputs))))
        (supportOrder (canonicalSchedule (r251NativeCapital True)))) **
    (r252PlanOrderRoute r45NameEq (supportOrder (canonicalSchedule (r251NativeCapital False)))
      (map (renameBackward (currentNameBijection (endpointRenaming (fst r250PairedInputs))))
        (supportOrder (canonicalSchedule (r251NativeCapital True)))) = Just route,
     CertifiedOperationalCanonicalPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
       (r250PairedTape False) (r250PairedTape True) (fst r250PairedInputs)
       (r251NativeCapital False) (r251NativeCapital True) r251NativeMappedSupports))
r252R251CanonicalQuery = r252SelectLegacyCanonicalRoute r45Protocol r45NameEq r45KeyEq
  (fst r250PairedInputs) (r251NativeCapital False) (r251NativeCapital True) r251NativeMappedSupports (r250PairedUnique False)
