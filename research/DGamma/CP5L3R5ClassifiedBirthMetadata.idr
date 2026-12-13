module DGamma.CP5L3R5ClassifiedBirthMetadata

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The accepted current birth and that side's closing classifier at the
||| same stamp are literally the same insertion action. Their trace and
||| physical ordinal, not merely the raw name, identify the metadata.
export
0 l3r5ClassifiedBirthMetadata :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  {actor : name} -> {stamp : RegistrationGeneration name} ->
  (current : CurrentGenerationBirth name key world error value trace actor stamp) ->
  (closed : DeletedGenerationClassification name key world error value nameEq trace stamp) ->
  (currentBirthParent current, currentBirthComponent current) =
    (ChildOf (deletedParent closed), deletedComponent closed)
l3r5ClassifiedBirthMetadata {name} {key} {world} {error} {value} {trace} {actor} {stamp} current closed =
  justInjective (cong metadata (trans (sym (rawClosingActionAtLocated name key world error value trace
    (OInsert actor (currentBirthParent current) (currentBirthComponent current)) (currentLocatedBirth current)))
    (trans (cong (\ordinal => rawClosingActionAt name key world error value ordinal trace)
      (cong generationBirthOrdinal (trans (sym (currentBirthStampExact current))
        (sym (deletedOccurrenceGeneration closed)))))
      (rawClosingActionAtLocated name key world error value trace
        (OInsert (generationName stamp) (ChildOf (deletedParent closed)) (deletedComponent closed))
        (generatedRegistrationActionOccurrence (deletedOccurrence closed))))))
  where
    metadata : Maybe (Action name key value world error) -> Maybe (Parent name, Component key value world error)
    metadata (Just (OInsert _ parent component)) = Just (parent, component)
    metadata _ = Nothing
