module DGamma.R251SelectedCanonicalBridge

import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceCrossTraceSpike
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
import DGamma.R246OperationalFinite
import DGamma.R246R8BridgeAfterFlat
import DGamma.R247R8BridgeFromOwnedCut
import DGamma.R247R8ExecutionFromSelection
import DGamma.R247R8FlatBridgeFromOwnedCut
import DGamma.R248R8FlatFromCanonicalSpan
import DGamma.R248ReplaySpanAllNameCut
import DGamma.R248SelectLegacyCanonicalAdjacent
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
import DGamma.R251BridgeAtSelectedCanonical
import DGamma.R251CanonicalLegacySelection
import DGamma.R251NativeBlocks
import DGamma.R251NativeBridge
import DGamma.R251NativeCanonicalRelay
import DGamma.R251NativeCapital
import DGamma.R251NativeMappedSupports
import DGamma.R251NativeReplayPremises
import DGamma.R251SelectedCanonical
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Close the bridge on the canonical selector's own positive result.
||| The bridge has the returned operational trace and actual finite origin
||| fold as indices; its right canonical endpoint is independently built.
public export
0 r251SelectedCanonicalBridge :
  (operational : CertifiedOperationalCanonicalPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (r250PairedTape False) (r250PairedTape True) (fst r250PairedInputs)
    (r251NativeCapital False) (r251NativeCapital True) r251NativeMappedSupports **
    (r251CanonicalLegacySelection = Just operational,
     ReplayedCanonicalEndpointBridge Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
       (r250PairedTape False) (r250PairedTape True) (fst r250PairedInputs) (r251NativeCapital False)
       (operationalTargetTrace operational)
       (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized operational)))
       (r251NativeCapital True)))
r251SelectedCanonicalBridge = attach r251SelectedCanonical r251BridgeAtSelectedCanonical
  where
    0 attach : {packet : Type} -> {relation : packet -> Type} -> {seen : Maybe packet} ->
      (selected : (returned : packet ** seen = Just returned)) ->
      ((returned : packet) -> relation returned) ->
      (returned : packet ** (seen = Just returned, relation returned))
    attach (returned ** exact) prove = (returned ** (exact, prove returned))
