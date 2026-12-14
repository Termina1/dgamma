module DGamma.CP5L3R7ClosedSameRootMetadata

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R7ClosedRootParentImage
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| If the two closed births nominate the same external root actor, its
||| exact accepted parent generation and actual PARENT component coincide
||| by native root history. This does not equate the two yielded children.
export
0 l3r7ClosedSameRootMetadata :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  (roots : ExternalRootBirthCorrespondence mapping Z left Z right) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  {leftStamp, rightStamp : RegistrationGeneration name} ->
  (closedL : L3R6ScannerDiscardOrigin name key world error value nameEq left Z left leftStamp) ->
  (closedR : L3R6ScannerDiscardOrigin name key world error value nameEq right Z right rightStamp) ->
  (0 rooted : currentBirthParent (discardParentBirth closedL) = Root) ->
  (0 sharedRaw : discardParent closedL = discardParent closedR) ->
  ( generationForward mapping (activationParentGeneration (discardActivation closedL)) =
      activationParentGeneration (discardActivation closedR),
    (Root, currentBirthComponent (discardParentBirth closedL)) =
      (currentBirthParent (discardParentBirth closedR), currentBirthComponent (discardParentBirth closedR)))
l3r7ClosedSameRootMetadata {name} {key} {world} {error} {value}
  {nameEq} {keyEq} {mapping} {right} roots unique closedL closedR rooted sharedRaw =
  case l3r7ClosedRootParentImage roots closedL rooted of
    (image ** exact) => connect (discardParent closedL) (discardParent closedR)
      (currentBirthComponent (discardParentBirth closedL)) image exact (discardParentBirth closedR) sharedRaw
  where
    0 connect : (leftOwner, rightOwner : name) -> (component : Component key value world error) ->
      (image : LocatedActionOccurrence (OInsert leftOwner Root component) right) ->
      generationForward mapping (activationParentGeneration (discardActivation closedL)) = locatedRegistrationGeneration image ->
      (other : CurrentGenerationBirth name key world error value right rightOwner
        (activationParentGeneration (discardActivation closedR))) -> leftOwner = rightOwner ->
      ( generationForward mapping (activationParentGeneration (discardActivation closedL)) =
          activationParentGeneration (discardActivation closedR),
        (Root, component) = (currentBirthParent other, currentBirthComponent other))
    connect owner _ component image exact other Refl =
      (trans exact (trans (cong (MkRegistrationGeneration owner)
        (uniqueInsertionPosition unique owner Root (currentBirthParent other) component
          (currentBirthComponent other) image (currentLocatedBirth other))) (sym (currentBirthStampExact other))),
       uniqueRawBirthMetadata name key world error value nameEq keyEq right unique owner Root
         (currentBirthParent other) component (currentBirthComponent other) image (currentLocatedBirth other))
