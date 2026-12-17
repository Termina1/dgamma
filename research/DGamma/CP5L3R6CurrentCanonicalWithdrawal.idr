module DGamma.CP5L3R6CurrentCanonicalWithdrawal

import DGamma.Calculus
import DGamma.Coeffects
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

||| Original uniqueness upgrades raw withdrawal to a genuine member of this
||| canonical schedule's exact withdrawn-generation list at the current stamp.
export
0 l3r6CurrentCanonicalWithdrawal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq trace) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq trace) ->
  (actor : name) ->
  (0 withdrawn : Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule capital)))) ->
  (stamp : RegistrationGeneration name) -> CurrentGenerationBirth name key world error value trace actor stamp ->
  Elem stamp (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule capital)))
l3r6CurrentCanonicalWithdrawal capital unique actor withdrawn stamp current =
  case endpointNameHasWithdrawnGeneration (canonicalEndpoint (canonicalSchedule capital)) actor withdrawn of
    (ordinal ** member) =>
      case l3r1ClassifiedInsertOccurrence (canonicalWithdrawnClassified capital (MkRegistrationGeneration actor ordinal) member) of
        (located ** exact) =>
          replace {p = \generation => Elem generation (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule capital)))}
            (sym (trans (currentBirthStampExact current)
              (trans (cong (MkRegistrationGeneration actor)
                (uniqueInsertionPosition unique actor (currentBirthParent current)
                  (ChildOf (deletedParent (canonicalWithdrawnClassified capital (MkRegistrationGeneration actor ordinal) member)))
                  (currentBirthComponent current) (deletedComponent (canonicalWithdrawnClassified capital (MkRegistrationGeneration actor ordinal) member))
                  (currentLocatedBirth current) located)) exact))) member
