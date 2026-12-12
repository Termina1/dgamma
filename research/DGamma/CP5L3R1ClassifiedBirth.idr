module DGamma.CP5L3R1ClassifiedBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5O21EndpointIdentitySpike
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the ordinal of the actual classified generated O-Insert in the
||| original tape. Its retained stamp links the ordinary occurrence to the
||| exact withdrawn generation; no arbitrary birth of that name is chosen.
export
0 l3r1ClassifiedInsertOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} ->
  {original : Transitions initial finalState} ->
  {generation : RegistrationGeneration name} ->
  (classified : DeletedGenerationClassification name key world error value nameEq original generation) ->
  (birth : LocatedActionOccurrence (OInsert (generationName generation) (ChildOf (deletedParent classified))
    (deletedComponent classified)) original ** locatedRegistrationGeneration birth = generation)
l3r1ClassifiedInsertOccurrence
  (MkDeletedGenerationClassification parent component
    (MkLocatedGeneratedRegistration before afterState earlier edge suffix action decomposition) stamp closes) =
  (MkLocatedActionOccurrence before afterState earlier edge suffix action decomposition ** stamp)


||| Left raw omission selects a classified birth on its OWN original tape.
||| The actual present row owns a current birth in the accepted scanner; the
||| original uniqueness proof identifies the two exact ordinal stamps.
export
0 l3r1LeftPresentAtDiscardedBirth :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  AcceptedDeletionScannerCapital name key world error value protocol nameEq keyEq
    left right sameInputs leftCapital rightCapital ->
  UniqueRawNameInsertions name key world error value nameEq keyEq left ->
  (selected : name) ->
  Elem selected (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital))) ->
  (observed : Fiber name key value world error) ->
  lookupFiber {name = name} {key = key} {value = value} {world = world}
    {error = error} @{nameEq} selected (registry leftFinal) = Just observed ->
  (birth : Nat **
    (lookupCurrentGeneration @{nameEq} selected (leftFinalGenerations (generatedRegistrationTree sameInputs)) =
      Just (MkRegistrationGeneration selected birth),
     Elem (MkRegistrationGeneration selected birth) (leftDeletedGenerations (generatedRegistrationTree sameInputs))))
l3r1LeftPresentAtDiscardedBirth name key world error value nameEq keyEq protocol
  left right sameInputs leftCapital rightCapital scanner unique selected withdrawn observed found =
    case endpointNameHasWithdrawnGeneration (canonicalEndpoint (canonicalSchedule leftCapital)) selected withdrawn of
      (birth ** chosen) =>
        connect birth chosen
          (leftDeletedClosingClassification scanner (MkRegistrationGeneration selected birth) chosen)
          (acceptedLeftEndpointIdentityCapital name key world error value nameEq keyEq left right sameInputs
            (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
            (replayInitialEmpty (chainReplayCapital (capitalPremises leftCapital))) unique selected observed found)
  where
    0 connect : (birth : Nat) ->
      (chosen : Elem (MkRegistrationGeneration selected birth)
        (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule leftCapital)))) ->
      (classified : DeletedGenerationClassification name key world error value nameEq left
        (MkRegistrationGeneration selected birth)) ->
      AcceptedEndpointBirthIdentity name key world error value nameEq left
        (leftFinalGenerations (generatedRegistrationTree sameInputs)) selected ->
      (ordinal : Nat **
        (lookupCurrentGeneration @{nameEq} selected (leftFinalGenerations (generatedRegistrationTree sameInputs)) =
          Just (MkRegistrationGeneration selected ordinal),
         Elem (MkRegistrationGeneration selected ordinal) (leftDeletedGenerations (generatedRegistrationTree sameInputs))))
    connect birth chosen classified identity =
      case l3r1ClassifiedInsertOccurrence classified of
        (occurrence ** exactStamp) =>
          (birth **
            (trans (endpointIdentityCurrent identity)
              (cong Just (trans (endpointIdentityEveryBirth identity (ChildOf (deletedParent classified))
                (deletedComponent classified) occurrence) exactStamp)),
             leftWithdrawnInAcceptedScanner scanner (MkRegistrationGeneration selected birth) chosen))


||| Right raw omission selects a classified birth on its OWN original tape.
||| The actual present row owns a current birth in the accepted scanner; the
||| original uniqueness proof identifies the two exact ordinal stamps.
export
0 l3r1RightPresentAtDiscardedBirth :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  AcceptedDeletionScannerCapital name key world error value protocol nameEq keyEq
    left right sameInputs leftCapital rightCapital ->
  UniqueRawNameInsertions name key world error value nameEq keyEq right ->
  (selected : name) ->
  Elem selected (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital))) ->
  (observed : Fiber name key value world error) ->
  lookupFiber {name = name} {key = key} {value = value} {world = world}
    {error = error} @{nameEq} selected (registry rightFinal) = Just observed ->
  (birth : Nat **
    (lookupCurrentGeneration @{nameEq} selected (rightFinalGenerations (generatedRegistrationTree sameInputs)) =
      Just (MkRegistrationGeneration selected birth),
     Elem (MkRegistrationGeneration selected birth) (rightDeletedGenerations (generatedRegistrationTree sameInputs))))
l3r1RightPresentAtDiscardedBirth name key world error value nameEq keyEq protocol
  left right sameInputs leftCapital rightCapital scanner unique selected withdrawn observed found =
    case endpointNameHasWithdrawnGeneration (canonicalEndpoint (canonicalSchedule rightCapital)) selected withdrawn of
      (birth ** chosen) =>
        connect birth chosen
          (rightDeletedClosingClassification scanner (MkRegistrationGeneration selected birth) chosen)
          (acceptedRightEndpointIdentityCapital name key world error value nameEq keyEq left right sameInputs
            (replayAligned (chainReplayCapital (capitalPremises rightCapital)))
            (replayInitialEmpty (chainReplayCapital (capitalPremises rightCapital))) unique selected observed found)
  where
    0 connect : (birth : Nat) ->
      (chosen : Elem (MkRegistrationGeneration selected birth)
        (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule rightCapital)))) ->
      (classified : DeletedGenerationClassification name key world error value nameEq right
        (MkRegistrationGeneration selected birth)) ->
      AcceptedEndpointBirthIdentity name key world error value nameEq right
        (rightFinalGenerations (generatedRegistrationTree sameInputs)) selected ->
      (ordinal : Nat **
        (lookupCurrentGeneration @{nameEq} selected (rightFinalGenerations (generatedRegistrationTree sameInputs)) =
          Just (MkRegistrationGeneration selected ordinal),
         Elem (MkRegistrationGeneration selected ordinal) (rightDeletedGenerations (generatedRegistrationTree sameInputs))))
    connect birth chosen classified identity =
      case l3r1ClassifiedInsertOccurrence classified of
        (occurrence ** exactStamp) =>
          (birth **
            (trans (endpointIdentityCurrent identity)
              (cong Just (trans (endpointIdentityEveryBirth identity (ChildOf (deletedParent classified))
                (deletedComponent classified) occurrence) exactStamp)),
             rightWithdrawnInAcceptedScanner scanner (MkRegistrationGeneration selected birth) chosen))
