module DGamma.R252R251CanonicalBridge

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceCrossTraceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R246OperationalFinite
import DGamma.R250NativeCuts
import DGamma.R250PairedInputs
import DGamma.R250PairedTape
import DGamma.R251BridgeAtSelectedCanonical
import DGamma.R251NativeCapital
import DGamma.R251NativeMappedSupports
import DGamma.R252OrderRoute
import DGamma.R252PlanOrderRoute
import DGamma.R252R251CanonicalQuery
import DGamma.R252R251CanonicalSelected
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| Supply the existing identity-span bridge consumer with the new
||| selector's own trace and finite correspondence. The other leg is
||| proved independently by R251. This does not apply the fourth clause.
public export
0 r252R251CanonicalBridge :
  ReplayedCanonicalEndpointBridge Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (r250PairedTape False) (r250PairedTape True) (fst r250PairedInputs) (r251NativeCapital False)
    (operationalTargetTrace (snd (snd (fst r252R251CanonicalSelected))))
    (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite
      (selectedPermutationRealized (snd (snd (fst r252R251CanonicalSelected)))))) (r251NativeCapital True)
r252R251CanonicalBridge = r251BridgeAtSelectedCanonical (snd (snd (fst r252R251CanonicalSelected)))
