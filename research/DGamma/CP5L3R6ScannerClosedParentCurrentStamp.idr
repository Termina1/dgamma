module DGamma.CP5L3R6ScannerClosedParentCurrentStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R6ScannerClosingMetadata
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The scanner activation of this exact closed child names the same parent
||| generation as the original current environment. No cross-side equation.
export
0 l3r6ScannerClosedParentCurrentStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (whole : Transitions initial finalState) -> (stamp : RegistrationGeneration name) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq whole) ->
  (origin : L3R6ScannerDiscardOrigin name key world error value nameEq whole Z whole stamp) ->
  (classified : DeletedGenerationClassification name key world error value nameEq whole stamp) ->
  (current : RegistrationGeneration name) -> CurrentGenerationBirth name key world error value whole (deletedParent classified) current ->
  activationParentGeneration (discardActivation origin) = current
l3r6ScannerClosedParentCurrentStamp {name} {key} {world} {error} {value} nameEq keyEq whole stamp unique origin classified current currentBirth =
  authenticatedBirthStampsSame name key world error value nameEq keyEq whole unique (deletedParent classified)
    (activationParentGeneration (discardActivation origin)) current
    (replace {p = \parent => CurrentGenerationBirth name key world error value whole parent
      (activationParentGeneration (discardActivation origin))}
      (cong fst (l3r6ScannerClosingMetadata nameEq keyEq whole stamp unique origin classified)) (discardParentBirth origin))
    currentBirth
