module DGamma.CP5NativePruningGeneration

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5NativeReductionPruning
import DGamma.CP5VestigialPruning
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

0 generatedActionStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} -> {trace : Transitions initial finalState} ->
  {actor, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration actor parent component trace) ->
  MkRegistrationGeneration actor (locatedActionOrdinal (generatedRegistrationActionOccurrence birth)) = registrationGeneration birth
generatedActionStamp (MkLocatedGeneratedRegistration _ _ _ _ _ _ _) = Refl

||| A listed original resident is pruned at its actual current generation.
||| The exact generated occurrence comes from the same reduction's historical
||| accounting; raw uniqueness identifies its location with the live scan.
export
0 reductionWithdrawalCurrentBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} -> (trace : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq trace) ->
  (reduction : ClosingFreeReduction name key world error value protocol nameEq keyEq trace) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq trace) ->
  (scan : GenerationScanResult name key world error value nameEq Z [] trace) ->
  (actor : name) -> Elem actor (endpointWithdrawnNames (cumulativeEndpoint reduction)) ->
  (cell : Fiber name key value world error) ->
  lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry finalState) = Just cell ->
  (stamp : RegistrationGeneration name **
    (lookupCurrentGeneration @{nameEq} actor (scanFinalLive scan) = Just stamp,
     Elem stamp (endpointWithdrawnGenerations (cumulativeEndpoint reduction))))
reductionWithdrawalCurrentBirth {name} {key} {world} {error} {value} nameEq keyEq protocol trace premises reduction unique scan actor omitted cell found =
  case currentDomainFromEmptyScan name key world error value nameEq keyEq trace (scanFinalOrdinal scan) (scanFinalLive scan)
      (generationScan scan) (replayAligned (chainReplayCapital premises)) (replayInitialEmpty (chainReplayCapital premises)) actor cell found of
    (stamp ** live) => (stamp ** (live, selected stamp (currentBirthFromGenerationScan name key world error value nameEq trace
      (scanFinalOrdinal scan) (scanFinalLive scan) (generationScan scan) actor stamp live)))
  where
    0 selected : (stamp : RegistrationGeneration name) -> CurrentGenerationBirth name key world error value trace actor stamp ->
      Elem stamp (endpointWithdrawnGenerations (cumulativeEndpoint reduction))
    selected stamp current = case endpointNameHasWithdrawnGeneration (cumulativeEndpoint reduction) actor omitted of
      (ordinal ** member) => case withdrawnRegistrationRemoved (cumulativeRegistrationAccounting reduction)
          (MkRegistrationGeneration actor ordinal) member of
        (parent ** component ** birth ** (exact, _)) => replace {p = \generation => Elem generation (endpointWithdrawnGenerations (cumulativeEndpoint reduction))}
          (sym (trans (currentBirthStampExact current) (trans (cong (MkRegistrationGeneration actor)
            (uniqueInsertionPosition unique actor (currentBirthParent current) (ChildOf parent)
              (currentBirthComponent current) component (currentLocatedBirth current) (generatedRegistrationActionOccurrence birth)))
            (trans (generatedActionStamp birth) exact)))) member

||| Every physical leaf deletion is selected by the authenticated original
||| birth ordinal, not merely by equality of the raw name. Historical births
||| without a current row do not produce deletion steps.
export
0 reductionPruningActorStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} -> (trace : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq trace) ->
  (reduction : ClosingFreeReduction name key world error value protocol nameEq keyEq trace) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq trace) ->
  (pruning : NativeReductionPruning name key world error value nameEq keyEq finalState (reducedFinal reduction) (cumulativeEndpoint reduction)) ->
  (actor : name) -> Elem actor (pruningActors (pruningSteps (reductionPruned pruning))) ->
  (stamp : RegistrationGeneration name **
    (lookupCurrentGeneration @{nameEq} actor (scanFinalLive (scanGenerations nameEq Z [] trace)) = Just stamp,
     Elem stamp (endpointWithdrawnGenerations (cumulativeEndpoint reduction))))
reductionPruningActorStamp nameEq keyEq protocol trace premises reduction unique pruning actor deleted =
  case pruningActorOrigin (pruningSteps (reductionPruned pruning)) actor deleted of
    (cell ** (selected, found)) => reductionWithdrawalCurrentBirth nameEq keyEq protocol trace premises reduction unique
      (scanGenerations nameEq Z [] trace) actor selected cell found
