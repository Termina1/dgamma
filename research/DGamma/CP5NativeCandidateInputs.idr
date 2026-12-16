module DGamma.CP5NativeCandidateInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R7ReverseExternalBirths
import DGamma.CP5NativeCandidateBirths
import DGamma.CP5NativeCandidateControls
import DGamma.CP5NativeCandidateGenerations
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5NativeCandidateRegistrations
import DGamma.CP5NativeCandidateRemoval
import DGamma.CP5NativeCandidateRootBirths
import DGamma.CP5NativeCandidateSiteControls
import DGamma.CP5NativeCandidateSiteMap
import DGamma.CP5NativeCandidateSiteRegistrations
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 reverseGeneration : {name : Type} -> RegistrationGenerationBijection name -> RegistrationGenerationBijection name
reverseGeneration rho = MkRegistrationGenerationBijection (generationBackward rho) (generationForward rho)
  (generationRightInverse rho) (generationLeftInverse rho)

private
0 reverseEvent : {name, key, world, error : Type} -> {value : key -> Type} -> {rho : RegistrationGenerationBijection name} ->
  {a, b : RegistrationEvent name key world error value} -> RegistrationEventMatch rho a b -> RegistrationEventMatch (reverseGeneration rho) b a
reverseEvent {rho} {a} (MkRegistrationEventMatch component la ra lp rp child parent slot) =
  MkRegistrationEventMatch (sym component) ra la rp lp
    (trans (cong (generationBackward rho) (sym child)) (generationLeftInverse rho (eventChildGeneration a)))
    (trans (cong (generationBackward rho) (sym parent)) (generationLeftInverse rho (activationParentGeneration la)))
    (sym slot)

private
0 lifetimesFromPhysicalInputs :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (capL : ReplayInvariantBundle name key world error value protocol ne ke left) ->
  (capR : ReplayInvariantBundle name key world error value protocol ne ke right) ->
  NoClosingEpisodes name key world error value ne ke left -> NoClosingEpisodes name key world error value ne ke right ->
  UniqueRawNameInsertions name key world error value ne ke left -> UniqueRawNameInsertions name key world error value ne ke right ->
  (rho : NameBijection name) -> (mapping : RegistrationGenerationBijection name) ->
  (tree : RegistrationCorrespondenceByGeneration ne mapping left right) ->
  rootProjection ne left = rootProjection ne right -> ExternalRootBirthCorrespondence mapping 0 left 0 right ->
  GeneratedOrchestrationPaired name key world error value ne left right mapping ->
  BirthOwnerCoordinates left (renameForward rho) (generationForward mapping) ->
  BirthOwnerCoordinates right (renameBackward rho) (generationBackward mapping) -> CandidateLifetimes left right rho mapping
lifetimesFromPhysicalInputs {name} {key} {world} {error} {value} ne ke left right capL capR noCloseL noCloseR uniqueL uniqueR
    rho mapping tree literal roots paired rawL rawR =
  MkCandidateLifetimes
    (readCandidateBirthPeer mapping (renameForward rho) capL noCloseL (leftChronologyScan scanned) (rightChronologyScan scanned)
      (o20ChronologyLeftCovered (chronologyPairing scanned)) roots rawL)
    (readCandidateBirthPeer (reverseGeneration mapping) (renameBackward rho) capR noCloseR (rightChronologyScan scanned) (leftChronologyScan scanned)
      reverseCoverage (l3r7ReverseExternalBirths roots) rawR)
    (candidateRootCoordinatesFixed mapping (renameForward rho) roots rawL)
    (candidateRootCoordinatesFixed (reverseGeneration mapping) (renameBackward rho) (l3r7ReverseExternalBirths roots) rawR)
    (candidateRemovalPeer ne ke left right (replayAligned capL) (replayInitialEmpty capL) uniqueL literal
      (renameForward rho) (generationForward mapping) (candidateRootCoordinatesFixed mapping (renameForward rho) roots rawL) rawL
      (\source => (pairedForward paired source ** (pairedForwardKind paired source, pairedForwardGeneration paired source))))
    (candidateRemovalPeer ne ke right left (replayAligned capR) (replayInitialEmpty capR) uniqueR (sym literal)
      (renameBackward rho) (generationBackward mapping)
      (candidateRootCoordinatesFixed (reverseGeneration mapping) (renameBackward rho) (l3r7ReverseExternalBirths roots) rawR) rawR
      (\target => (pairedBackward paired target ** (pairedBackwardKind paired target, pairedBackwardGeneration paired target))))
  where
    0 scanned : O20PairedNativeChronologies name key world error value ne mapping left right (leftFinalIndex tree) (rightFinalIndex tree)
    scanned = o20AcceptedChronologyPairing ne left right mapping tree

    0 reverseCoverage : (event : RegistrationEvent name key world error value) -> Elem event (rightChronology scanned) ->
      (peer : RegistrationEvent name key world error value **
        (Elem peer (leftChronology scanned), RegistrationEventMatch (reverseGeneration mapping) event peer))
    reverseCoverage event member = case o20ChronologyRightCovered (chronologyPairing scanned) event member of
      (peer ** (found, matched)) => (peer ** (found, reverseEvent matched))

public export
record NativeCandidateInputMatch {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (protocol : RegistrationProtocol key value world error)
  {initial, endL, endR : SystemState name key value world error}
  (left : Transitions initial endL) (right : Transitions initial endR) (rho : NameBijection name) where
  constructor MkNativeCandidateInputMatch
  0 candidateInputs : SameOrchestrationModuloGenerated ne ke left right
  0 candidateInputCapital : NativeEpisodeInputs protocol candidateInputs
  0 candidateAcceptedNames : currentNameBijection (endpointRenaming candidateInputs) = rho

||| Upgrade historical input agreement to the actual CP3 same-input bundle.
||| The current endpoint generation clauses are proved from reachable
||| lifetimes and do not require a separate endpoint-matching oracle.
export
0 nativeCandidateInputCapital :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (capL : ReplayInvariantBundle name key world error value protocol ne ke left) ->
  (capR : ReplayInvariantBundle name key world error value protocol ne ke right) ->
  NoClosingEpisodes name key world error value ne ke left -> NoClosingEpisodes name key world error value ne ke right ->
  UniqueRawNameInsertions name key world error value ne ke left -> UniqueRawNameInsertions name key world error value ne ke right ->
  (rho : NameBijection name) -> (mapping : RegistrationGenerationBijection name) ->
  (tree : RegistrationCorrespondenceByGeneration ne mapping left right) ->
  {siteL, siteR : Nat} ->
  GenerationTraceScan ne 0 [] left siteL (leftFinalGenerations tree) ->
  GenerationTraceScan ne 0 [] right siteR (rightFinalGenerations tree) ->
  SameExternalOrchestration ne left right -> ExternalRootBirthCorrespondence mapping 0 left 0 right ->
  GeneratedOrchestrationPaired name key world error value ne left right mapping ->
  BirthOwnerCoordinates left (renameForward rho) (generationForward mapping) ->
  BirthOwnerCoordinates right (renameBackward rho) (generationBackward mapping) -> NativeCandidateInputMatch ne ke protocol left right rho
nativeCandidateInputCapital ne ke protocol left right capL capR noCloseL noCloseR uniqueL uniqueR rho mapping tree scanL scanR
    external roots paired rawL rawR =
  case candidateCurrentRenaming ne ke left right (replayAligned capL) (replayAligned capR) (replayInitialEmpty capL)
      uniqueL uniqueR rho mapping tree scanL scanR
      (lifetimesFromPhysicalInputs ne ke left right capL capR noCloseL noCloseR uniqueL uniqueR rho mapping tree
        (matchedRootProjection external) roots paired rawL rawR) of
    (current ** exact) => MkNativeCandidateInputMatch (MkSameOrchestrationModuloGenerated mapping external roots tree current)
      (MkNativeEpisodeInputs capL capR uniqueL uniqueR paired) exact

||| Finite roster interface to Part (2), usable on a reduced source and a
||| checked selected candidate. The two native scans supply the actual
||| final generation environments. The required matches refer only to input
||| occurrences, not to endpoint coverage or to an agreeing replay path.
export
0 nativeCandidateInputRows :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (capL : ReplayInvariantBundle name key world error value protocol ne ke left) ->
  (capR : ReplayInvariantBundle name key world error value protocol ne ke right) ->
  NoClosingEpisodes name key world error value ne ke left -> NoClosingEpisodes name key world error value ne ke right ->
  UniqueRawNameInsertions name key world error value ne ke left -> UniqueRawNameInsertions name key world error value ne ke right ->
  (rho : NameBijection name) -> (mapping : RegistrationGenerationBijection name) ->
  {indexL, indexR : RegistrationIndexState name} -> {eventsL, eventsR : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex left indexL eventsL ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex right indexR eventsR ->
  (external : SameExternalOrchestration ne left right) ->
  ((a, b : RegistrationGeneration name) -> Elem (a, b) (candidateRootBirthPairs 0 0 external) -> generationForward mapping a = b) ->
  length eventsL = length eventsR ->
  ((row : RegistrationEvent name key world error value) -> Elem row eventsR ->
    (mate : RegistrationEvent name key world error value ** (Elem mate eventsL, RegistrationEventMatch mapping mate row))) ->
  CandidateControlSites mapping (l3r13ControlRoster ne 0 [] left) (l3r13ControlRoster ne 0 [] right) ->
  BirthOwnerCoordinates left (renameForward rho) (generationForward mapping) ->
  BirthOwnerCoordinates right (renameBackward rho) (generationBackward mapping) -> NativeCandidateInputMatch ne ke protocol left right rho
nativeCandidateInputRows ne ke protocol left right capL capR noCloseL noCloseR uniqueL uniqueR rho mapping scanL scanR
    external rootRows counts births controls rawL rawR =
  case candidateRegistrationTree scanL scanR counts births of
    (tree ** (finalLeftExact, finalRightExact)) => case candidateScanGenerations scanL of
      (siteL ** domainL) => case candidateScanGenerations scanR of
        (siteR ** domainR) => nativeCandidateInputCapital ne ke protocol left right capL capR noCloseL noCloseR uniqueL uniqueR
          rho mapping tree
          (replace {p = \env => GenerationTraceScan ne 0 [] left siteL env} (sym (cong indexedLiveGenerations finalLeftExact)) domainL)
          (replace {p = \env => GenerationTraceScan ne 0 [] right siteR env} (sym (cong indexedLiveGenerations finalRightExact)) domainR)
          external (candidateRootBirthsCoupled 0 0 external mapping rootRows)
          (candidateGeneratedPaired ne left right mapping controls) rawL rawR

||| Native input capital for two admitted words of the same reference IDs.
||| Raw coordinates are literally identical. Closing-free replay capital,
||| root-command chronology and the parent-local birth position law suffice:
||| uniqueness, birth generations and both generated-control directions are
||| all read back from the common physical slot IDs.
export
0 nativeCandidateInputFromIDs :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (capL : ReplayInvariantBundle name key world error value protocol ne ke left) ->
  (capR : ReplayInvariantBundle name key world error value protocol ne ke right) ->
  NoClosingEpisodes name key world error value ne ke left -> NoClosingEpisodes name key world error value ne ke right ->
  (uniqueL : UniqueRawNameInsertions name key world error value ne ke left) ->
  (ids : NativeCandidateIDs ne ke left right) -> rootProjection ne left = rootProjection ne right ->
  {indexL, indexR : RegistrationIndexState name} -> {eventsL, eventsR : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex left indexL eventsL ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex right indexR eventsR ->
  CandidateRegistrationPositions (generationThroughSites (literalSiteMap (literalSiteReplayFromIDs ids))) eventsL eventsR ->
  NativeCandidateInputMatch ne ke protocol left right identityNameBijection
nativeCandidateInputFromIDs {name} {key} {world} {error} {value} ne ke protocol left right capL capR noCloseL noCloseR uniqueL ids external
    {indexL} {indexR} {eventsL} {eventsR} scanL scanR local =
  case candidateRegistrationTreeFromSites sites uniqueR capL capR noCloseL noCloseR scanL scanR local of
    (tree ** (indexLExact, indexRExact)) => case candidateScanGenerations scanL of
      (siteL ** domainL) => case candidateScanGenerations scanR of
        (siteR ** domainR) => nativeCandidateInputCapital ne ke protocol left right capL capR noCloseL noCloseR uniqueL uniqueR
          identityNameBijection (generationThroughSites (literalSiteMap sites)) tree
          (replace {p = \env => GenerationTraceScan ne 0 [] left siteL env} (sym (cong indexedLiveGenerations indexLExact)) domainL)
          (replace {p = \env => GenerationTraceScan ne 0 [] right siteR env} (sym (cong indexedLiveGenerations indexRExact)) domainR)
          (sameRootsFromProjection ne left right external)
          (candidateRootBirthsFromSites sites uniqueR (sameRootsFromProjection ne left right external))
          (candidateGeneratedPairedFromSites ne ke left right (replayAligned capL) (replayAligned capR)
            (replayInitialEmpty capL) uniqueL uniqueR sites) (\_, _, _, _ => Refl) (\_, _, _, _ => Refl)
  where
    0 sites : LiteralSiteReplay left right
    sites = literalSiteReplayFromIDs ids

    0 uniqueR : UniqueRawNameInsertions name key world error value ne ke right
    uniqueR = candidateUniqueFromIDs ids uniqueL
