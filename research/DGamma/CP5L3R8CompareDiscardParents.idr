module DGamma.CP5L3R8CompareDiscardParents

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R7CompareGeneratedParents
import DGamma.CP5L3R7ObserveClosedRootParents
import DGamma.CP5L3R8ScannedClosingClassification
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| One comparison step on arbitrary original discard origins. The
||| recursive successor consists of two actual closing classifications at
||| the exact immediate-parent stamps, without a claim that they match.
export
0 l3r8CompareDiscardParents :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  (left : Transitions leftFirst leftEnd) -> (right : Transitions rightFirst rightEnd) ->
  (mapping : RegistrationGenerationBijection name) ->
  (roots : ExternalRootBirthCorrespondence mapping Z left Z right) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right) ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  {stampL, stampR : RegistrationGeneration name} ->
  (originL : L3R6ScannerDiscardOrigin name key world error value nameEq left Z left stampL) ->
  (originR : L3R6ScannerDiscardOrigin name key world error value nameEq right Z right stampR) ->
  Either
    (DeletedGenerationClassification name key world error value nameEq left (activationParentGeneration (discardActivation originL)),
     DeletedGenerationClassification name key world error value nameEq right (activationParentGeneration (discardActivation originR)))
    (Either
      (Not (generationForward mapping (activationParentGeneration (discardActivation originL)) =
        activationParentGeneration (discardActivation originR)))
      ( generationForward mapping (activationParentGeneration (discardActivation originL)) =
          activationParentGeneration (discardActivation originR),
        currentBirthComponent (discardParentBirth originL) = currentBirthComponent (discardParentBirth originR)))
l3r8CompareDiscardParents {name} {key} {world} {error} {value}
  nameEq keyEq left right mapping roots registrations uniqueL uniqueR originL originR =
  case l3r7ObserveClosedRootParents roots uniqueL uniqueR originL originR of
    Right (Left refutes) => Right (Left refutes)
    Right (Right (paired, metadata)) => Right (Right (paired, cong snd metadata))
    Left (_ ** _ ** (generatedL, generatedR)) =>
      case l3r7CompareGeneratedParents nameEq keyEq left right mapping registrations uniqueL uniqueR
        (discardParentBirth originL) (discardParentBirth originR) generatedL generatedR of
        Right resolved => Right resolved
        Left ((eventL ** birthL ** (exactL, closesL)), (eventR ** birthR ** (exactR, closesR))) =>
          Left
            (replace {p = DeletedGenerationClassification name key world error value nameEq left}
              (sym exactL) (l3r8ScannedClosingClassification nameEq eventL birthL closesL),
             replace {p = DeletedGenerationClassification name key world error value nameEq right}
              (sym exactR) (l3r8ScannedClosingClassification nameEq eventR birthR closesR))
