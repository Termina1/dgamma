module DGamma.R251NativeCanonicalRelay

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
import DGamma.R250DoneGeneratedReplayLaws
import DGamma.R250MovedSuffix
import DGamma.R250NativeCuts
import DGamma.R250NativeDoneWithBirths
import DGamma.R250NativeEdges
import DGamma.R250NativeEndCut
import DGamma.R250NativeLinearizes
import DGamma.R250NativePairedOrigins
import DGamma.R250PairedBridgeGivenBlocks
import DGamma.R250PairedCapitalGivenBlocks
import DGamma.R250PairedInputs
import DGamma.R250PairedInputsA9
import DGamma.R250PairedNoClosing
import DGamma.R250PairedPlacement
import DGamma.R250PairedReductions
import DGamma.R250PairedTape
import DGamma.R250PairedUnique
import DGamma.R250RightFirstCuts
import DGamma.R251NativeBlocks
import DGamma.R251NativeBridge
import DGamma.R251NativeCapital
import DGamma.R251NativeReplayPremises
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Reflexive right leg of the replay span: native Done canonicalization
||| on each independently run tape preserves its checked endpoint index.
||| This says nothing about the identity of the selector's returned trace.
public export
0 r251NativeCanonicalRelay : RelationalReplayEndpoint Nat R45Key Unit String R45Value r45NameEq r45KeyEq
  (canonicalFinal (canonicalSchedule (r251NativeCapital False)))
  (canonicalFinal (canonicalSchedule (r251NativeCapital True)))
r251NativeCanonicalRelay = relationalReplayEndpointReflexiveSpike r45NameEq r45KeyEq (r250Cut 12)
  (replayFinalWellFormed r251NativeReplayPremises)
