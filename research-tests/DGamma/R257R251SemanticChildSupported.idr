module DGamma.R257R251SemanticChildSupported

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceCrossTraceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250ChildSupport
import DGamma.R250NativeCuts
import DGamma.R250PairedInputs
import DGamma.R250PairedTape
import DGamma.R251NativeCapital
import DGamma.R251NativeMappedSupports
import DGamma.R251NativeReplayPremises
import DGamma.R257ControlActiveExact
import DGamma.R257R251SemanticOperational

import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5O20AllNameSynchronizationSpike
import DGamma.CP5O20SupportedBridgeAssemblySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.R249ClosingFreeDone
import DGamma.R249FixedOrderAlreadySorted
import DGamma.R249IdentityCanonicalEndpoint
import DGamma.R250CommonPrefix
import DGamma.R250DoneGeneratedReplayLaws
import DGamma.R250MovedSuffix
import DGamma.R250NativeDoneWithBirths
import DGamma.R250NativeEdges
import DGamma.R250NativeEndCut
import DGamma.R250NativeLinearizes
import DGamma.R250NativePairedOrigins
import DGamma.R250PairedBridgeGivenBlocks
import DGamma.R250PairedCapitalGivenBlocks
import DGamma.R250PairedInputsA9
import DGamma.R250PairedNoClosing
import DGamma.R250PairedPlacement
import DGamma.R250PairedReductions
import DGamma.R250PairedUnique
import DGamma.R250RightFirstCuts
import DGamma.R251NativeBlocks
import DGamma.R251NativeBridge
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Child3 is supported at the actual semantic output. Relate the active
||| bit through the native replay quotient, never by endpoint equality.
public export
0 r257R251SemanticChildSupported :
  isSupported @{r45NameEq} @{r45KeyEq} 3 (operationalTargetFinal r257R251SemanticOperational) = True
r257R251SemanticChildSupported = trans
  (replaySupportMatchesActive (operationalTargetPremises r257R251SemanticOperational) 3)
  (trans (sym (r257ControlActiveExact r45NameEq
    (replayedControls (operationalPermutationEndpoint r45NameEq r45KeyEq
      (selectedPermutationRealized r257R251SemanticOperational))) 3))
    (trans (sym (replaySupportMatchesActive r251NativeReplayPremises 3)) (snd (snd r250ChildSupport))))
