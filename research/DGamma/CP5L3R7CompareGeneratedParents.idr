module DGamma.CP5L3R7CompareGeneratedParents

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R7GeneratedParentImageLeft
import DGamma.CP5L3R7GeneratedParentImageRight
import DGamma.CP5L3R7ImageComparedWithCurrent
import DGamma.CP5L3R7SamePhysicalBirthMetadata
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| For two native generated parents, follow a retained birth of EITHER.
||| Where one exists we decide the stamp relation with exact COMPONENT
||| metadata, not ancestor raw-name identity. Otherwise return both actual
||| earlier discard classifications rather than an unexplained unknown.
export
0 l3r7CompareGeneratedParents :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  (left : Transitions leftFirst leftEnd) -> (right : Transitions rightFirst rightEnd) ->
  (mapping : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right) ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  {ownerL, ownerR, ancestorL, ancestorR : name} -> {stampL, stampR : RegistrationGeneration name} ->
  (parentL : CurrentGenerationBirth name key world error value left ownerL stampL) ->
  (parentR : CurrentGenerationBirth name key world error value right ownerR stampR) ->
  (0 generatedL : currentBirthParent parentL = ChildOf ancestorL) ->
  (0 generatedR : currentBirthParent parentR = ChildOf ancestorR) ->
  Either
    ((event : RegistrationEvent name key world error value **
      birth : ScannedRegistrationBirth name key world error value Z left event **
      (stampL = eventChildGeneration event, DeletedClosingRegistration event (afterActionOccurrence (scannedLocatedBirth birth)))),
     (event : RegistrationEvent name key world error value **
      birth : ScannedRegistrationBirth name key world error value Z right event **
      (stampR = eventChildGeneration event, DeletedClosingRegistration event (afterActionOccurrence (scannedLocatedBirth birth)))))
    (Either (Not (generationForward mapping stampL = stampR))
      (generationForward mapping stampL = stampR, currentBirthComponent parentL = currentBirthComponent parentR))
l3r7CompareGeneratedParents {name} {key} {world} {error} {value}
  nameEq keyEq left right mapping registrations uniqueL uniqueR {ownerL} {ownerR} {stampL} {stampR}
  parentL parentR generatedL generatedR =
  case l3r7GeneratedParentImageLeft nameEq keyEq left right mapping registrations uniqueL parentL generatedL of
    Right (actor ** owner ** image ** mapped) => Right (viaLeft actor owner image mapped)
    Left closedL => case l3r7GeneratedParentImageRight nameEq keyEq left right mapping registrations uniqueR parentR generatedR of
      Right (actor ** owner ** image ** mapped) => Right (viaRight actor owner image mapped)
      Left closedR => Left (closedL, closedR)
  where
    inverseMap : RegistrationGenerationBijection name
    inverseMap = MkRegistrationGenerationBijection (generationBackward mapping) (generationForward mapping)
      (generationRightInverse mapping) (generationLeftInverse mapping)

    Conclusion : Type
    Conclusion = Either (Not (generationForward mapping stampL = stampR))
      (generationForward mapping stampL = stampR, currentBirthComponent parentL = currentBirthComponent parentR)

    0 viaLeft : (actor, owner : name) ->
      (image : LocatedActionOccurrence (OInsert actor (ChildOf owner) (currentBirthComponent parentL)) right) ->
      generationForward mapping stampL = locatedRegistrationGeneration image -> Conclusion
    viaLeft actor owner image mapped =
      case l3r7ImageComparedWithCurrent nameEq keyEq right uniqueR mapping stampL stampR actor ownerR
        (ChildOf owner) (currentBirthComponent parentL) image mapped parentR of
        Yes (agreement, metadata) => Right (agreement, cong snd metadata)
        No impossibleMatch => Left (\agreement => impossibleMatch (agreement, snd
          (l3r7SamePhysicalBirthMetadata right image (currentLocatedBirth parentR)
            (trans (sym mapped) (trans agreement (currentBirthStampExact parentR))))))

    0 viaRight : (actor, owner : name) ->
      (image : LocatedActionOccurrence (OInsert actor (ChildOf owner) (currentBirthComponent parentR)) left) ->
      generationBackward mapping stampR = locatedRegistrationGeneration image -> Conclusion
    viaRight actor owner image mapped =
      case l3r7ImageComparedWithCurrent nameEq keyEq left uniqueL inverseMap stampR stampL actor ownerL
        (ChildOf owner) (currentBirthComponent parentR) image mapped parentL of
        Yes (backwards, metadata) => Right (trans (cong (generationForward mapping) (sym backwards))
          (generationRightInverse mapping stampR), sym (cong snd metadata))
        No impossibleMatch => Left (denyRight image mapped impossibleMatch)
      where
        0 denyRight :
          (located : LocatedActionOccurrence (OInsert actor (ChildOf owner) (currentBirthComponent parentR)) left) ->
          generationBackward mapping stampR = locatedRegistrationGeneration located ->
          Not (generationBackward mapping stampR = stampL,
            (ChildOf owner, currentBirthComponent parentR) = (currentBirthParent parentL, currentBirthComponent parentL)) ->
          Not (generationForward mapping stampL = stampR)
        denyRight located imageExact refutes forwards = refutes
          (trans (cong (generationBackward mapping) (sym forwards)) (generationLeftInverse mapping stampL),
           snd (l3r7SamePhysicalBirthMetadata left located (currentLocatedBirth parentL)
             (trans (sym imageExact) (trans (cong (generationBackward mapping) (sym forwards))
               (trans (generationLeftInverse mapping stampL) (currentBirthStampExact parentL))))))
