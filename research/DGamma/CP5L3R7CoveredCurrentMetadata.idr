module DGamma.CP5L3R7CoveredCurrentMetadata

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5SupportedBirthCoverageSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Identify the actual covered generated birth with the scanner's stamped
||| current birth of that name. Both source insertion witnesses are consumed;
||| the result applies to either a retained or discarded classification.
export
0 l3r7CoveredCurrentMetadata :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq tape) ->
  {events : List (RegistrationEvent name key world error value)} -> {owner : name} ->
  {stamp : RegistrationGeneration name} ->
  (current : CurrentGenerationBirth name key world error value tape owner stamp) ->
  (covered : ClassifiedGeneratedBirth name key world error value Z tape events owner) ->
  ( stamp = eventChildGeneration (coveredEvent covered),
    (currentBirthParent current, currentBirthComponent current) =
      (ChildOf (eventParent (coveredEvent covered)), eventComponent (coveredEvent covered)))
l3r7CoveredCurrentMetadata {name} {key} {world} {error} {value}
  nameEq keyEq tape unique {stamp} current covered =
  compareCurrent (coveredEvent covered) (coveredBirth covered) current (coveredChild covered)
  where
    0 compareCurrent : (event : RegistrationEvent name key world error value) ->
      (birth : ScannedRegistrationBirth name key world error value Z tape event) ->
      {actor : name} -> (observed : CurrentGenerationBirth name key world error value tape actor stamp) ->
      eventChild event = actor ->
      ( stamp = eventChildGeneration event,
        (currentBirthParent observed, currentBirthComponent observed) = (ChildOf (eventParent event), eventComponent event))
    compareCurrent event birth observed Refl =
      (currentBirthMatchesScannedEvent name key world error value nameEq keyEq tape unique event birth stamp observed,
       uniqueRawBirthMetadata name key world error value nameEq keyEq tape unique (eventChild event)
        (currentBirthParent observed) (ChildOf (eventParent event)) (currentBirthComponent observed) (eventComponent event)
        (currentLocatedBirth observed) (scannedLocatedBirth birth))
