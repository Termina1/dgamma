module DGamma.CP5L3R7ImageComparedWithCurrent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Compare a REAL cross-trace image occurrence with the other original's
||| actual current birth. Agreement of raw actors can be checked; if equal,
||| uniqueness proves the precise stamp AND immutable metadata agreement. If
||| different, generation agreement itself is impossible (not merely absent).
export
0 l3r7ImageComparedWithCurrent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq trace) ->
  (mapping : RegistrationGenerationBijection name) ->
  (source, target : RegistrationGeneration name) ->
  (imageActor, selectedActor : name) -> (imageParent : Parent name) ->
  (imageComponent : Component key value world error) ->
  (image : LocatedActionOccurrence (OInsert imageActor imageParent imageComponent) trace) ->
  (0 mapped : generationForward mapping source = locatedRegistrationGeneration image) ->
  (actual : CurrentGenerationBirth name key world error value trace selectedActor target) ->
  Dec (generationForward mapping source = target,
    (imageParent, imageComponent) = (currentBirthParent actual, currentBirthComponent actual))
l3r7ImageComparedWithCurrent {name} {key} {world} {error} {value}
  nameEq keyEq trace unique mapping source target imageActor selectedActor imageParent imageComponent image mapped actual =
    case decEq @{nameEq} imageActor selectedActor of
      Yes shared => Yes (join imageActor selectedActor image mapped actual shared)
      No distinct => No (\(sameStamp, _) => distinct (cong generationName
        (trans (sym mapped) (trans sameStamp (currentBirthStampExact actual)))))
  where
    0 join : (owner, actor : name) ->
      (located : LocatedActionOccurrence (OInsert owner imageParent imageComponent) trace) ->
      generationForward mapping source = locatedRegistrationGeneration located ->
      (current : CurrentGenerationBirth name key world error value trace actor target) -> owner = actor ->
      (generationForward mapping source = target,
        (imageParent, imageComponent) = (currentBirthParent current, currentBirthComponent current))
    join owner _ located forwards current Refl =
      (trans forwards (trans (cong (MkRegistrationGeneration owner)
        (uniqueInsertionPosition unique owner imageParent (currentBirthParent current) imageComponent
          (currentBirthComponent current) located (currentLocatedBirth current))) (sym (currentBirthStampExact current))),
       uniqueRawBirthMetadata name key world error value nameEq keyEq trace unique owner imageParent
         (currentBirthParent current) imageComponent (currentBirthComponent current) located (currentLocatedBirth current))
