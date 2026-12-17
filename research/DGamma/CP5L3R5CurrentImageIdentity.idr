module DGamma.CP5L3R5CurrentImageIdentity

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Two accepted current observations identify their raw coordinates exactly
||| when they identify the same generation. Both directions use the actual
||| scanner, not a new bijection or injectivity of generationName alone.
export
0 l3r5CurrentImageIdentity :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (mapping : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right) ->
  (image, actual : name) -> (imageStamp, actualStamp : RegistrationGeneration name) ->
  (0 imageCurrent : lookupCurrentGeneration @{nameEq} image (rightFinalGenerations registrations) = Just imageStamp) ->
  (0 actualCurrent : lookupCurrentGeneration @{nameEq} actual (rightFinalGenerations registrations) = Just actualStamp) ->
  ( (imageStamp = actualStamp) -> (image = actual),
    (image = actual) -> (imageStamp = actualStamp) )
l3r5CurrentImageIdentity {name} {key} {world} {error} {value} nameEq left right mapping registrations
  image actual imageStamp actualStamp imageCurrent actualCurrent =
    (\sameStamp => trans (sym (cong generationName (currentBirthStampExact
      (acceptedRightCurrentBirth name key world error value nameEq left right mapping registrations image imageStamp imageCurrent))))
       (trans (cong generationName sameStamp) (cong generationName (currentBirthStampExact
         (acceptedRightCurrentBirth name key world error value nameEq left right mapping registrations actual actualStamp actualCurrent)))),
     \sameName => justInjective (trans (sym imageCurrent)
       (trans (cong (\owner => lookupCurrentGeneration @{nameEq} owner (rightFinalGenerations registrations)) sameName) actualCurrent)))
