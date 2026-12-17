module DGamma.R252R251ScheduleReadback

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
import DGamma.R252CanonicalCertificate
import DGamma.R252OrderRoute
import DGamma.R252PlanOrderRoute
import DGamma.R252R251CanonicalQuery
import DGamma.R252R251CanonicalSelected
import DGamma.R252RequestedCertificate
import DGamma.R252SelectLegacyCanonicalRoute
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| Match the genuine canonical return's executed certificate to every
||| producer request, retaining its exact returned schedule.
public export
0 r252R251ScheduleReadback :
  R252RequestedCertificate (fst (fst r252R251CanonicalSelected))
    (selectedActorPermutation (snd (snd (fst r252R251CanonicalSelected))))
r252R251ScheduleReadback = r252CanonicalCertificate r45Protocol r45NameEq r45KeyEq
  {left = r250PairedTape False} {right = r250PairedTape True}
  (fst r250PairedInputs) (r251NativeCapital False) (r251NativeCapital True) r251NativeMappedSupports (r250PairedUnique False)
  (fst r252R251CanonicalSelected) (snd r252R251CanonicalSelected)
