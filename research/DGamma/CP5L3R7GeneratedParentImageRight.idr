module DGamma.CP5L3R7GeneratedParentImageRight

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

||| Use the accepted scanner's inverse match on a RIGHT parent's own
||| retained birth, even if its child's birth was discarded. If the parent's
||| birth was discarded too, retain that true classification instead.
export
0 l3r7GeneratedParentImageRight :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  (left : Transitions leftFirst leftEnd) -> (right : Transitions rightFirst rightEnd) ->
  (mapping : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  {actor, ancestor : name} -> {stamp : RegistrationGeneration name} ->
  (parent : CurrentGenerationBirth name key world error value right actor stamp) ->
  (0 generated : currentBirthParent parent = ChildOf ancestor) ->
  Either
    (event : RegistrationEvent name key world error value **
     birth : ScannedRegistrationBirth name key world error value Z right event **
       (stamp = eventChildGeneration event,
        DeletedClosingRegistration event (afterActionOccurrence (scannedLocatedBirth birth))))
    (opposite : name ** oppositeParent : name **
      image : LocatedActionOccurrence (OInsert opposite (ChildOf oppositeParent) (currentBirthComponent parent)) left **
        generationBackward mapping stamp = locatedRegistrationGeneration image)
l3r7GeneratedParentImageRight {name} {key} {world} {error} {value}
  nameEq keyEq left right mapping registrations unique {actor} {ancestor} {stamp} parent generated =
    examine (acceptedRightBirthCoverage name key world error value nameEq left right mapping registrations
      actor ancestor (currentBirthComponent parent)
      (replace {p = \role => LocatedActionOccurrence (OInsert actor role (currentBirthComponent parent)) right}
        generated (currentLocatedBirth parent)))
  where
    0 imageOf : (event : RegistrationEvent name key world error value) ->
      (birth : ScannedRegistrationBirth name key world error value Z left event) ->
      (wanted : Component key value world error) -> eventComponent event = wanted ->
      generationBackward mapping stamp = eventChildGeneration event ->
      (image : LocatedActionOccurrence (OInsert (eventChild event) (ChildOf (eventParent event)) wanted) left **
        generationBackward mapping stamp = locatedRegistrationGeneration image)
    imageOf event birth _ Refl exact = (scannedLocatedBirth birth ** trans exact (scannedBirthStampExact birth))

    0 examine : (coverage : ClassifiedGeneratedBirth name key world error value Z right
      (rightScannedEvents (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right mapping registrations)) actor) ->
      Either
        (event : RegistrationEvent name key world error value ** birth : ScannedRegistrationBirth name key world error value Z right event **
          (stamp = eventChildGeneration event, DeletedClosingRegistration event (afterActionOccurrence (scannedLocatedBirth birth))))
        (opposite : name ** oppositeParent : name **
          image : LocatedActionOccurrence (OInsert opposite (ChildOf oppositeParent) (currentBirthComponent parent)) left **
            generationBackward mapping stamp = locatedRegistrationGeneration image)
    examine coverage =
      case l3r7CoveredCurrentMetadata nameEq keyEq right unique parent coverage of
        (atStamp, actualComponent) => case coveredClassification coverage of
          Right closes => Left (coveredEvent coverage ** coveredBirth coverage ** (atStamp, closes))
          Left retained =>
            case matchedEventBackward (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right mapping registrations)
              (coveredEvent coverage) retained of
              (event ** (inLeft, paired)) =>
                case imageOf event (leftScannedBirths (acceptedAuthenticatedRegistrationMatching name key world error value
                      nameEq left right mapping registrations) event inLeft) (currentBirthComponent parent)
                      (trans (matchedComponent paired) (sym (cong snd actualComponent)))
                      (trans (cong (generationBackward mapping) atStamp)
                        (trans (sym (cong (generationBackward mapping) (matchedChildGeneration paired)))
                          (generationLeftInverse mapping (eventChildGeneration event)))) of
                  (image ** exact) => Right (eventChild event ** eventParent event ** image ** exact)
