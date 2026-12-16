module DGamma.CP5O20SynchronizedConvergenceSpike

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignControlCore
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5ConfluenceCrossTraceSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5O20CanonicalOrdinalAttachmentSpike
import DGamma.CP5O20CanonicalSynchronizationModuloSpike
import DGamma.CP5O20CurrentNameRebaseSpike
import DGamma.CP5O20RootOrdinalBoundarySpike
import DGamma.CP5O20RootReplayLawProducerSpike
import DGamma.CP5O20OccurrenceStampedHistorySpike
import DGamma.CP5O20AllNameSynchronizationSpike
import DGamma.CP5O20EpisodeSynchronizationSpike
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5O20LiveStampSynchronizationSpike
import DGamma.CP5O20WellFormedRebaseSpike
import DGamma.CP5O20SupportedBridgeAssemblySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5GeneratedOrchestrationMatched
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The live stamp of an actual replayed endpoint row is the forward image
||| of the same name's authentic original stamp. Use the genuine target
||| scan and actual occurrence origins rather than casting generation tables.
export
0 replayScanTrackedStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, sourceFinal, targetFinal : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> (target : Transitions initial targetFinal) ->
  (replay : ActionRegistrationReplayCorrespondence name key world error value source target) ->
  O20RootReplayOrdinals name key world error value replay ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  (targetOrdinal : Nat) -> (targetLive : GenerationEnvironment name) ->
  GenerationTraceScan nameEq Z [] target targetOrdinal targetLive ->
  (selected : name) -> (sourceStamp : RegistrationGeneration name) ->
  CurrentGenerationBirth name key world error value source selected sourceStamp ->
  (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} selected (registry targetFinal) = Just fiber ->
  lookupCurrentGeneration @{nameEq} selected targetLive = Just (generationForward (replayGenerationRenaming replay) sourceStamp)
replayScanTrackedStamp {name} {key} {world} {error} {value} nameEq keyEq target replay roots unique premises targetOrdinal targetLive scan selected sourceStamp sourceBirth fiber present =
  case currentDomainFromEmptyScan name key world error value nameEq keyEq target targetOrdinal targetLive scan
    (replayAligned premises) (replayInitialEmpty premises) selected fiber present of
      (targetStamp ** found) => trans found (cong Just (sym
        (o20ReplayCurrentBirthStamps {nameEq} {keyEq} replay roots unique selected sourceStamp targetStamp
          sourceBirth (currentBirthFromGenerationScan name key world error value nameEq
            target targetOrdinal targetLive scan selected targetStamp found))))

||| Reflect a physical matched-stamp equation across the two native replay
||| maps. This uses injectivity of the RIGHT replay on full stamps.
0 reflectReplayedStampMatch : {name : Type} ->
  (leftReplay, original, rightReplay : RegistrationGenerationBijection name) ->
  (leftStamp, rightStamp : RegistrationGeneration name) ->
  generationForward (o20ReplayOrdinalBijection leftReplay original rightReplay)
    (generationForward leftReplay leftStamp) = generationForward rightReplay rightStamp ->
  generationForward original leftStamp = rightStamp
reflectReplayedStampMatch leftReplay original rightReplay leftStamp rightStamp matched =
  trans (sym (generationLeftInverse rightReplay (generationForward original leftStamp)))
    (trans (cong (generationBackward rightReplay)
      (trans (sym (cong (\origin => generationForward rightReplay (generationForward original origin))
        (generationLeftInverse leftReplay leftStamp))) matched))
      (generationLeftInverse rightReplay rightStamp))

0 renamedPresentRight :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {renaming : NameBijection name} -> {fiber : Fiber name key value world error} ->
  (observed : Maybe (Fiber name key value world error)) ->
  MaybeFiberRelatedBy renaming (Just fiber) observed ->
  (row : Fiber name key value world error ** observed = Just row)
renamedPresentRight (Just row) (RenamedPresent related) = (row ** Refl)

stampEquality : {name : Type} -> DecEq name => DecEq (RegistrationGeneration name)
stampEquality = %search

||| Rebase a present source name using the exact *two* live stamps of the
||| paired history. The left original stamp authenticates the ACCEPTED
||| endpoint name. The right original stamp authenticates the history name.
||| No global agreement, unsupported-name agreement, or endpoint cut at the
||| desired bijection is assumed.
export
0 synchronizedPresentNameAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  {matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)} ->
  {operational : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq
    left right inputs leftCapital rightCapital matching} ->
  (execution : PermutedCanonicalExecution name key world error value protocol nameEq keyEq
    left right inputs leftCapital rightCapital operational) ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 generatedMatched : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  (synchronization : o20CanonicalSynchronizationGoalModulo execution leftUnique rightUnique generatedMatched) ->
  (selected : name) -> (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} selected (registry (operationalTargetFinal operational)) = Just fiber ->
  renameForward (moduloBijection synchronization) selected = renameForward (expectedBridgeBijection inputs) selected
synchronizedPresentNameAgreement {name} {key} {world} {error} {value} nameEq keyEq protocol
  left right inputs leftCapital rightCapital {operational} execution leftUnique rightUnique generatedMatched synchronization selected fiber present =
  case foreignControlLookupFound nameEq selected (registry (operationalTargetFinal operational))
    (registry (canonicalFinal (canonicalSchedule leftCapital))) fiber present
    (fiberControlMaybeSymmetric (controlPointwise (replayedControls (composedPermutationEndpoint execution)) selected)) of
    MkForeignRelatedFiberFound leftFiber leftPresent _ =>
      case o20CanonicalPresentForwardName name key world error value protocol nameEq keyEq (stampEquality @{nameEq})
        left right (generatedGenerationBijection inputs) (generatedRegistrationTree inputs) (endpointRenaming inputs)
        leftCapital leftUnique selected leftFiber leftPresent of
        (leftStamp ** (leftFound, acceptedName)) =>
          case renamedPresentRight
            (lookupFiber @{nameEq} (renameForward (moduloBijection synchronization) selected)
              (registry (canonicalFinal (canonicalSchedule rightCapital))))
            (replace {p = \observed => MaybeFiberRelatedBy (moduloBijection synchronization) observed
              (lookupFiber @{nameEq} (renameForward (moduloBijection synchronization) selected)
                (registry (canonicalFinal (canonicalSchedule rightCapital))))}
              present (allNameControls (o20ModuloFixedRuntimeCut synchronization
                (replayInitialEmpty (canonicalReplayPremises leftCapital))) selected)) of
            (rightFiber ** rightPresent) =>
              case o20CanonicalPresentBackwardName name key world error value protocol nameEq keyEq (stampEquality @{nameEq})
                left right (generatedGenerationBijection inputs) (generatedRegistrationTree inputs) (endpointRenaming inputs)
                rightCapital rightUnique (renameForward (moduloBijection synchronization) selected) rightFiber rightPresent of
                (rightStamp ** (rightFound, _)) =>
                  agree leftStamp rightStamp leftFound rightFound rightFiber rightPresent acceptedName
  where
    0 agree : (leftStamp, rightStamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} selected (leftFinalGenerations (generatedRegistrationTree inputs)) = Just leftStamp ->
      lookupCurrentGeneration @{nameEq} (renameForward (moduloBijection synchronization) selected)
        (rightFinalGenerations (generatedRegistrationTree inputs)) = Just rightStamp ->
      (rightFiber : Fiber name key value world error) ->
      lookupFiber @{nameEq} (renameForward (moduloBijection synchronization) selected)
        (registry (canonicalFinal (canonicalSchedule rightCapital))) = Just rightFiber ->
      o20HistoricalTarget (generatedGenerationBijection inputs) leftStamp = renameForward (expectedBridgeBijection inputs) selected ->
      renameForward (moduloBijection synchronization) selected = renameForward (expectedBridgeBijection inputs) selected
    agree leftStamp rightStamp leftFound rightFound rightFiber rightPresent acceptedName =
      trans (sym (cong generationName (currentBirthStampExact rightBirth)))
        (trans (sym (cong generationName (reflectReplayedStampMatch
          (replayGenerationRenaming leftReplay) (generatedGenerationBijection inputs)
          (replayGenerationRenaming (canonicalOccurrenceCorrespondence rightCapital)) leftStamp rightStamp
          (justInjective (trans (sym (trans (o20ModuloLiveStampsMatch synchronization selected)
            (cong (map (generationForward (o20ReplayOrdinalBijection (replayGenerationRenaming leftReplay)
              (generatedGenerationBijection inputs) (replayGenerationRenaming (canonicalOccurrenceCorrespondence rightCapital)))))
              leftTracked))) rightTracked))))) acceptedName)
      where
        0 leftReplay : ActionRegistrationReplayCorrespondence name key world error value left (operationalTargetTrace operational)
        leftReplay = composeActionRegistrationReplayCorrespondence
          (canonicalOccurrenceCorrespondence leftCapital) (permutationOccurrenceCorrespondence execution)

        0 rightBirth : CurrentGenerationBirth name key world error value right
          (renameForward (moduloBijection synchronization) selected) rightStamp
        rightBirth = acceptedRightCurrentBirth name key world error value nameEq left right
          (generatedGenerationBijection inputs) (generatedRegistrationTree inputs) _ rightStamp rightFound

        0 leftTracked : lookupCurrentGeneration @{nameEq} selected (moduloLeftLive synchronization) =
          Just (generationForward (replayGenerationRenaming leftReplay) leftStamp)
        leftTracked = replayScanTrackedStamp nameEq keyEq (operationalTargetTrace operational) leftReplay
          (o20PermutedCanonicalRootReplayOrdinals execution) leftUnique (operationalTargetPremises operational)
          _ _ (moduloLeftScan synchronization) selected leftStamp
          (acceptedLeftCurrentBirth name key world error value nameEq left right
            (generatedGenerationBijection inputs) (generatedRegistrationTree inputs) selected leftStamp leftFound) fiber present

        0 rightTracked : lookupCurrentGeneration @{nameEq} (renameForward (moduloBijection synchronization) selected)
          (moduloRightLive synchronization) = Just (generationForward
            (replayGenerationRenaming (canonicalOccurrenceCorrespondence rightCapital)) rightStamp)
        rightTracked = replayScanTrackedStamp nameEq keyEq (canonicalTrace (canonicalSchedule rightCapital))
          (canonicalOccurrenceCorrespondence rightCapital) (o20CanonicalRootReplayOrdinals rightCapital)
          rightUnique (canonicalReplayPremises rightCapital) _ _ (moduloRightScan synchronization)
          _ rightStamp rightBirth rightFiber rightPresent

||| Given occurrence synchronization of the two native schedules, derive
||| the exact CrossTrace result. Only the synchronization remains input:
||| neither an endpoint relation nor map agreement (even on unsupported
||| present names) is required. Theorem 73(2) still needs its extraction.
export
0 canonicalConvergenceFromSynchronization :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  {matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)} ->
  {operational : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq
    left right inputs leftCapital rightCapital matching} ->
  (execution : PermutedCanonicalExecution name key world error value protocol nameEq keyEq
    left right inputs leftCapital rightCapital operational) ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 generatedMatched : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  o20CanonicalSynchronizationGoalModulo execution leftUnique rightUnique generatedMatched ->
  CanonicalConvergenceResult name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital operational
canonicalConvergenceFromSynchronization {name} {key} {world} {error} {value}
  nameEq keyEq protocol left right inputs leftCapital rightCapital {operational} execution leftUnique rightUnique generatedMatched synchronization =
  MkCanonicalConvergenceResult execution
    (o20SupportedBridgeFromOwnedCut name key world error value nameEq keyEq protocol
      left right inputs leftCapital rightCapital leftUnique rightUnique generatedMatched
      (operationalTargetTrace operational) (permutationOccurrenceCorrespondence execution)
      (o20RebaseWellFormedCut nameEq keyEq (moduloBijection synchronization) (expectedBridgeBijection inputs)
        (operationalTargetFinal operational) (canonicalFinal (canonicalSchedule rightCapital))
        (replayFinalWellFormed (operationalTargetPremises operational))
        (o20ModuloFixedRuntimeCut synchronization (replayInitialEmpty (canonicalReplayPremises leftCapital)))
        (synchronizedPresentNameAgreement nameEq keyEq protocol left right inputs leftCapital rightCapital
          execution leftUnique rightUnique generatedMatched synchronization)))
