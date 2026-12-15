module DGamma.R257R251SemanticBridge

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
import DGamma.R257R251SemanticOperational
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| Relay from exactly the new singleton replay to the independent R251
||| right leg. This constructs the bridge, not a fourth-clause application.
public export
0 r257R251SemanticBridge :
  ReplayedCanonicalEndpointBridge Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (r250PairedTape False) (r250PairedTape True) (fst r250PairedInputs) (r251NativeCapital False)
    (operationalTargetTrace r257R251SemanticOperational)
    (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite
      (selectedPermutationRealized r257R251SemanticOperational))) (r251NativeCapital True)
r257R251SemanticBridge = r251BridgeAtSelectedCanonical r257R251SemanticOperational
