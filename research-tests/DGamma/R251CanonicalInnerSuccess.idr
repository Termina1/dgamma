module DGamma.R251CanonicalInnerSuccess

import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O20AllNameSynchronizationSpike
import DGamma.CP5O20SupportedBridgeAssemblySpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.R221BABlockShape
import DGamma.R224LegacySyntax
import DGamma.R247InspectOutsideLifecycle
import DGamma.R247SupportWordDecision
import DGamma.R248CheckLegacyBlocks
import DGamma.R248CheckNoGeneratedChild
import DGamma.R248CheckSwapSafety
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R248SelectLegacyAdjacent
import DGamma.R248SelectLegacyCanonicalAdjacent
import DGamma.R248SwapOrderWitness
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
import DGamma.R251AfterChild
import DGamma.R251AfterParent
import DGamma.R251AllSerialGaps
import DGamma.R251BeforeMembers
import DGamma.R251BlockBeforeFromGap
import DGamma.R251CanonicalLegacySelection
import DGamma.R251ChildEpisode
import DGamma.R251ComposeSerialGap
import DGamma.R251CursorGap
import DGamma.R251EmptySerialGap
import DGamma.R251FinishEpisode
import DGamma.R251FirstMovedEpisode
import DGamma.R251LastMovedEpisode
import DGamma.R251LastRootLeading
import DGamma.R251LastRootTrace
import DGamma.R251MovedTiling
import DGamma.R251NativeAfterParent
import DGamma.R251NativeAfterRoots
import DGamma.R251NativeBlocks
import DGamma.R251NativeCapital
import DGamma.R251NativeCoverage
import DGamma.R251NativeLegacySelection
import DGamma.R251NativeLegacySuccess
import DGamma.R251NativeMappedSupports
import DGamma.R251NativeRosterUnique
import DGamma.R251NativeStitchExact
import DGamma.R251NativeTiling
import DGamma.R251ParentEpisode
import DGamma.R251RangesFromGap
import DGamma.R251ReadJust
import DGamma.R251ReadYes
import DGamma.R251RootLeading
import DGamma.R251SerialDecomposition
import DGamma.R251SerialEpisode
import DGamma.R251SerialGap
import DGamma.R251SerialJoin
import DGamma.R251SerialTiling
import DGamma.R251SerialWindow
import DGamma.R251SharedExteriors
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| The canonical selector's inner call uses the original left trace and
||| geometry (its canonicalization is Done), and identity-maps the right
||| support word. Reuse the checked positive guard at that exact site.
public export
0 r251CanonicalInnerSuccess :
  isJust (r248SelectLegacyAdjacent r45Protocol r45NameEq r45KeyEq
    (supportOrder (canonicalSchedule (r251NativeCapital False)))
    (map (renameBackward (currentNameBijection (endpointRenaming (fst r250PairedInputs))))
      (supportOrder (canonicalSchedule (r251NativeCapital True))))
    (canonicalTrace (canonicalSchedule (r251NativeCapital False)))
    (canonicalActorBlockDecomposition (r251NativeCapital False))
    (canonicalReplayPremises (r251NativeCapital False))
    (capitalCanonicalUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
      (r251NativeCapital False) (r250PairedUnique False))) = True
r251CanonicalInnerSuccess =
  replace {p = \desired => isJust (r248SelectLegacyAdjacent r45Protocol r45NameEq r45KeyEq
    (supportOrder (canonicalSchedule (r251NativeCapital False))) desired
    (canonicalTrace (canonicalSchedule (r251NativeCapital False)))
    (canonicalActorBlockDecomposition (r251NativeCapital False))
    (canonicalReplayPremises (r251NativeCapital False))
    (capitalCanonicalUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
      (r251NativeCapital False) (r250PairedUnique False))) = True}
    (sym (cong (\rho => map (renameBackward rho) (supportOrder (canonicalSchedule (r251NativeCapital True))))
      (snd (snd r250PairedInputs))))
    (r251NativeLegacySuccess (canonicalReplayPremises (r251NativeCapital False))
      (capitalCanonicalUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
        (r251NativeCapital False) (r250PairedUnique False)))
