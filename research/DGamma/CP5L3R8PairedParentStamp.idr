module DGamma.CP5L3R8PairedParentStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R5ChildForcesParentCurrent
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R8DiscardCut
import DGamma.CP5L3R8DiscardParentCoordinate
import DGamma.CP5L3R8EndpointClosingMetadata
import DGamma.CP5L3R8PairedDiscardControl
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Once a current, childful parent pair is established, the accepted
||| endpoint map must match their exact earlier scanner stamps.
export
0 l3r8PairedParentStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions initial leftEnd} -> {right : Transitions initial rightEnd} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (premisesL : CanonicalizationPremises name key world error value protocol nameEq keyEq left) ->
  (premisesR : CanonicalizationPremises name key world error value protocol nameEq keyEq right) ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  {stampL, stampR : RegistrationGeneration name} ->
  (cutL : L3R8DiscardCut name key world error value nameEq left stampL) ->
  (cutR : L3R8DiscardCut name key world error value nameEq right stampR) ->
  (child : L3R8PairedDiscardControl name key world error value nameEq leftEnd rightEnd (expectedBridgeBijection inputs) stampL stampR) ->
  L3R8PairedDiscardControl name key world error value nameEq leftEnd rightEnd (expectedBridgeBijection inputs)
    (activationParentGeneration (discardActivation (cutOrigin cutL)))
    (activationParentGeneration (discardActivation (cutOrigin cutR))) ->
  generationForward (generatedGenerationBijection inputs) (activationParentGeneration (discardActivation (cutOrigin cutL))) =
    activationParentGeneration (discardActivation (cutOrigin cutR))
l3r8PairedParentStamp {name} {key} {world} {error} {value} {nameEq} {keyEq} {left} {right} {rightEnd}
  inputs premisesL premisesR uniqueL uniqueR {stampL} cutL cutR child parent =
  case acceptedLeftEndpointCurrent name key world error value nameEq keyEq left right
    (generatedGenerationBijection inputs) (generatedRegistrationTree inputs) (replayAligned (chainReplayCapital premisesL))
    (replayInitialEmpty (chainReplayCapital premisesL)) (generationName earlierL) (pairedDiscardLeft parent) (pairedDiscardLeftFound parent) of
    (finalL ** knownL) => case acceptedRightEndpointCurrent name key world error value nameEq keyEq left right
      (generatedGenerationBijection inputs) (generatedRegistrationTree inputs) (replayAligned (chainReplayCapital premisesR))
      (replayInitialEmpty (chainReplayCapital premisesR)) (generationName earlierR) (pairedDiscardRight parent) (pairedDiscardRightFound parent) of
      (finalR ** knownR) => case l3r5ChildForcesParentCurrent inputs (generationName earlierL) (generationName stampL)
        (pairedDiscardLeft child) (pairedDiscardLeftFound child)
        (trans (cong fst (l3r8EndpointClosingMetadata nameEq keyEq left premisesL uniqueL (cutClosing cutL)
          (pairedDiscardLeft child) (pairedDiscardLeftFound child)))
          (cong ChildOf (sym (l3r8DiscardParentCoordinate nameEq keyEq left uniqueL cutL)))) finalL knownL of
          (image ** (mapped, imageFound)) =>
            trans (cong (generationForward (generatedGenerationBijection inputs)) (sym (exactLeft finalL knownL)))
              (trans mapped (trans (justInjective (trans (sym imageFound)
                (trans (cong rightCurrent (pairedDiscardCoordinate parent)) knownR))) (exactRight finalR knownR)))
  where
    earlierL : RegistrationGeneration name
    earlierL = activationParentGeneration (discardActivation (cutOrigin cutL))

    earlierR : RegistrationGeneration name
    earlierR = activationParentGeneration (discardActivation (cutOrigin cutR))

    rightCurrent : name -> Maybe (RegistrationGeneration name)
    rightCurrent owner = lookupCurrentGeneration @{nameEq} owner (rightFinalGenerations (generatedRegistrationTree inputs))

    0 exactLeft : (seen : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} (generationName earlierL) (leftFinalGenerations (generatedRegistrationTree inputs)) = Just seen -> seen = earlierL
    exactLeft seen known = authenticatedBirthStampsSame name key world error value nameEq keyEq left uniqueL (generationName earlierL) seen earlierL
      (acceptedLeftCurrentBirth name key world error value nameEq left right (generatedGenerationBijection inputs)
        (generatedRegistrationTree inputs) (generationName earlierL) seen known)
      (replace {p = \owner => CurrentGenerationBirth name key world error value left owner earlierL}
        (sym (cong generationName (currentBirthStampExact (discardParentBirth (cutOrigin cutL))))) (discardParentBirth (cutOrigin cutL)))

    0 exactRight : (seen : RegistrationGeneration name) -> rightCurrent (generationName earlierR) = Just seen -> seen = earlierR
    exactRight seen known = authenticatedBirthStampsSame name key world error value nameEq keyEq right uniqueR (generationName earlierR) seen earlierR
      (acceptedRightCurrentBirth name key world error value nameEq left right (generatedGenerationBijection inputs)
        (generatedRegistrationTree inputs) (generationName earlierR) seen known)
      (replace {p = \owner => CurrentGenerationBirth name key world error value right owner earlierR}
        (sym (cong generationName (currentBirthStampExact (discardParentBirth (cutOrigin cutR))))) (discardParentBirth (cutOrigin cutR)))
