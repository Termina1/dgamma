module DGamma.CP5L3R4CurrentClosedBirth

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R1ClassifiedBirth
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The current mapped stamp of an original withdrawal is still the exact
||| classified closing-parent birth. Uniqueness compares the two located
||| original O-Inserts, not the current and historical bijections.
export
0 l3r4CurrentClosedBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq trace) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq trace) ->
  (actor : name) -> (0 withdrawal : Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule capital)))) ->
  (stamp : RegistrationGeneration name) ->
  CurrentGenerationBirth name key world error value trace actor stamp ->
  DeletedGenerationClassification name key world error value nameEq trace stamp
l3r4CurrentClosedBirth {name} {key} {world} {error} {value} nameEq keyEq {trace} capital unique actor withdrawal stamp current =
  case endpointNameHasWithdrawnGeneration (canonicalEndpoint (canonicalSchedule capital)) actor withdrawal of
    (ordinal ** member) =>
      authenticate ordinal (canonicalWithdrawnClassified capital (MkRegistrationGeneration actor ordinal) member)
  where
    0 authenticate : (ordinal : Nat) ->
      (classified : DeletedGenerationClassification name key world error value nameEq trace (MkRegistrationGeneration actor ordinal)) ->
      DeletedGenerationClassification name key world error value nameEq trace stamp
    authenticate ordinal classified =
      case l3r1ClassifiedInsertOccurrence classified of
        (located ** exact) =>
          replace {p = DeletedGenerationClassification name key world error value nameEq trace}
            (sym (trans (currentBirthStampExact current)
              (trans (cong (MkRegistrationGeneration actor)
                (uniqueInsertionPosition unique actor (currentBirthParent current)
                  (ChildOf (deletedParent classified)) (currentBirthComponent current) (deletedComponent classified)
                  (currentLocatedBirth current) located)) exact))) classified
