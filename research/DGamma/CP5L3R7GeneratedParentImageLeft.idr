module DGamma.CP5L3R7GeneratedParentImageLeft

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R7CoveredCurrentMetadata
import DGamma.CP5SupportedBirthCoverageSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a generated PARENT's own historical Insert, not its discarded
||| child's Insert. If this particular parent birth was retained, produce
||| its genuinely matched native opposite birth and component. Otherwise
||| return the authentic earlier generation's own closing classification.
export
0 l3r7GeneratedParentImageLeft :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  (left : Transitions leftFirst leftEnd) -> (right : Transitions rightFirst rightEnd) ->
  (mapping : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  {actor, ancestor : name} -> {stamp : RegistrationGeneration name} ->
  (parent : CurrentGenerationBirth name key world error value left actor stamp) ->
  (0 generated : currentBirthParent parent = ChildOf ancestor) ->
  Either
    (event : RegistrationEvent name key world error value **
     birth : ScannedRegistrationBirth name key world error value Z left event **
       (stamp = eventChildGeneration event,
        DeletedClosingRegistration event (afterActionOccurrence (scannedLocatedBirth birth))))
    (opposite : name ** oppositeParent : name **
      image : LocatedActionOccurrence (OInsert opposite (ChildOf oppositeParent) (currentBirthComponent parent)) right **
        generationForward mapping stamp = locatedRegistrationGeneration image)
l3r7GeneratedParentImageLeft {name} {key} {world} {error} {value}
  nameEq keyEq left right mapping registrations unique {actor} {ancestor} {stamp} parent generated =
    examine (acceptedLeftBirthCoverage name key world error value nameEq left right mapping registrations
      actor ancestor (currentBirthComponent parent)
      (replace {p = \role => LocatedActionOccurrence (OInsert actor role (currentBirthComponent parent)) left}
        generated (currentLocatedBirth parent)))
  where
    0 imageOf : (event : RegistrationEvent name key world error value) ->
      (birth : ScannedRegistrationBirth name key world error value Z right event) ->
      (wanted : Component key value world error) -> eventComponent event = wanted ->
      generationForward mapping stamp = eventChildGeneration event ->
      (image : LocatedActionOccurrence (OInsert (eventChild event) (ChildOf (eventParent event)) wanted) right **
        generationForward mapping stamp = locatedRegistrationGeneration image)
    imageOf event birth _ Refl exact = (scannedLocatedBirth birth ** trans exact (scannedBirthStampExact birth))

    0 examine : (coverage : ClassifiedGeneratedBirth name key world error value Z left
      (leftScannedEvents (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right mapping registrations)) actor) ->
      Either
        (event : RegistrationEvent name key world error value ** birth : ScannedRegistrationBirth name key world error value Z left event **
          (stamp = eventChildGeneration event, DeletedClosingRegistration event (afterActionOccurrence (scannedLocatedBirth birth))))
        (opposite : name ** oppositeParent : name **
          image : LocatedActionOccurrence (OInsert opposite (ChildOf oppositeParent) (currentBirthComponent parent)) right **
            generationForward mapping stamp = locatedRegistrationGeneration image)
    examine coverage =
      case l3r7CoveredCurrentMetadata nameEq keyEq left unique parent coverage of
        (atStamp, actualComponent) => case coveredClassification coverage of
          Right closes => Left (coveredEvent coverage ** coveredBirth coverage ** (atStamp, closes))
          Left retained =>
            case matchedEventForward (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right mapping registrations)
              (coveredEvent coverage) retained of
              (event ** (inRight, paired)) =>
                case imageOf event (rightScannedBirths (acceptedAuthenticatedRegistrationMatching name key world error value
                      nameEq left right mapping registrations) event inRight) (currentBirthComponent parent)
                      (sym (trans (cong snd actualComponent) (matchedComponent paired)))
                      (trans (cong (generationForward mapping) atStamp) (matchedChildGeneration paired)) of
                  (image ** exact) => Right (eventChild event ** eventParent event ** image ** exact)
