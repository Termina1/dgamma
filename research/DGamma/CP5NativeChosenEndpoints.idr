module DGamma.CP5NativeChosenEndpoints

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5NativeCandidateEndpoint
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5NativeCandidateInputs
import DGamma.CP5NativeCandidateSiteMap
import DGamma.CP5NativeCandidateSiteRegistrations
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5UniqueRawNameDeletion
import Decidable.Equality

%default total
%unbound_implicits off

||| Part (1) endpoint conclusion for the very same selected replay on both
||| legs. Only the reference reduction is decoded into the chosen slots;
||| the other source follows by the already proved order-free Part (2).
||| Both exact ambient/ordered-table observations are on the originals, and
||| both control observations use their actual Lemma-57 leaf prunings.
export
0 nativeChosenEndpointsFromIDs :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR, selectedEnd : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (reductionR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (selected : Transitions initial selectedEnd) ->
  ReplayInvariantBundle name key world error value protocol ne ke selected -> NoClosingEpisodes name key world error value ne ke selected ->
  (ids : NativeCandidateIDs ne ke (reducedTrace reductionR) selected) -> rootProjection ne (reducedTrace reductionR) = rootProjection ne selected ->
  {indexR, indexS : RegistrationIndexState name} -> {rowsR, rowsS : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex (reducedTrace reductionR) indexR rowsR ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex selected indexS rowsS ->
  CandidateRegistrationPositions (generationThroughSites (literalSiteMap (literalSiteReplayFromIDs ids))) rowsR rowsS ->
  (NativeCandidatePreserves (composeNameBijection (currentNameBijection (endpointRenaming inputs)) identityNameBijection) selectedEnd reductionL,
   NativeCandidatePreserves identityNameBijection selectedEnd reductionR)
nativeChosenEndpointsFromIDs {name} {key} {world} {error} {value} ne ke protocol left right inputs cap reductionL reductionR
    selected selectedCap selectedOpen ids roots scanR scanS positions = finish
  (nativeCandidateInputFromIDs ne ke protocol (reducedTrace reductionR) selected (chainReplayCapital (reducedPremises reductionR)) selectedCap
    (reducedClosingFree reductionR) selectedOpen
    (uniqueInsertionsAfterReduction name key world error value ne ke protocol reductionR (nativeRightUnique cap))
    ids roots scanR scanS positions)
  where
    0 finish : NativeCandidateInputMatch ne ke protocol (reducedTrace reductionR) selected identityNameBijection ->
      (NativeCandidatePreserves (composeNameBijection (currentNameBijection (endpointRenaming inputs)) identityNameBijection) selectedEnd reductionL,
       NativeCandidatePreserves identityNameBijection selectedEnd reductionR)
    finish matched = both (replace {p = \rho => NativeCandidatePreserves rho selectedEnd reductionR}
      (candidateAcceptedNames matched)
      (nativeCandidateThroughReduction ne ke protocol right selected (MkCanonicalizationPremises (nativeRightReplay cap)) reductionR
        (candidateInputs matched) (candidateInputCapital matched) selectedOpen))
      where
        0 both : NativeCandidatePreserves identityNameBijection selectedEnd reductionR ->
          (NativeCandidatePreserves (composeNameBijection (currentNameBijection (endpointRenaming inputs)) identityNameBijection) selectedEnd reductionL,
           NativeCandidatePreserves identityNameBijection selectedEnd reductionR)
        both rhs = (nativeCandidateOtherEndpoint ne ke protocol left right inputs cap reductionL reductionR identityNameBijection rhs, rhs)
