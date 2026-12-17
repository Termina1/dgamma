module DGamma.R251NativeBridge

import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O20AllNameSynchronizationSpike
import DGamma.CP5O20SupportedBridgeAssemblySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.R249ClosingFreeDone
import DGamma.R249FixedOrderAlreadySorted
import DGamma.R249IdentityCanonicalEndpoint
import DGamma.R250CommonPrefix
import DGamma.R250MovedSuffix
import DGamma.R250NativeCuts
import DGamma.R250NativeDoneWithBirths
import DGamma.R250NativeEdges
import DGamma.R250NativeEndCut
import DGamma.R250NativePairedOrigins
import DGamma.R250PairedBridgeGivenBlocks
import DGamma.R250PairedCapitalGivenBlocks
import DGamma.R250PairedInputs
import DGamma.R250PairedInputsA9
import DGamma.R250PairedTape
import DGamma.R250PairedUnique
import DGamma.R250RightFirstCuts
import DGamma.R251NativeBlocks
import DGamma.R251NativeCapital
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Close R250 C16 at both independently evaluated native decompositions.
||| This is the native occurrence bridge, not an operational permutation.
public export
0 r251NativeBridge :
  ReplayedCanonicalEndpointBridge Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (r250PairedTape False) (r250PairedTape True) (fst r250PairedInputs)
    (r251NativeCapital False) (r250PairedTape True) r250NativePairedOrigins (r251NativeCapital True)
r251NativeBridge = r250PairedBridgeGivenBlocks (r251NativeBlocks False) (r251NativeBlocks True)
