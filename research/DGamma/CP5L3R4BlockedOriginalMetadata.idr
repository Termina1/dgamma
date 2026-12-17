module DGamma.CP5L3R4BlockedOriginalMetadata

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read immutable metadata from each actual original birth in the pair
||| obtained on the blocked branch. Each equality is internal to one original:
||| a generation-map equation does not equate runtime components or parents.
export
0 l3r4ReadBlockedOriginalMetadata :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (0 uniqueLeft : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueRight : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (actor : name) ->
  (pair : O20HistoryBirthPair name key world error value (generatedGenerationBijection inputs) left right
    actor (renameForward (expectedBridgeBijection inputs) actor)) ->
  (leftFiber, rightFiber : Fiber name key value world error) ->
  (0 leftFound : lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry leftFinal) = Just leftFiber) ->
  (0 rightFound : lookupFiber {name} {key} {value} {world} {error} @{nameEq}
    (renameForward (expectedBridgeBijection inputs) actor) (registry rightFinal) = Just rightFiber) ->
  ((currentBirthParent (historyLeftBirth pair), currentBirthComponent (historyLeftBirth pair)) =
    (fiberParent leftFiber, fiberComponent leftFiber),
   (currentBirthParent (historyRightBirth pair), currentBirthComponent (historyRightBirth pair)) =
    (fiberParent rightFiber, fiberComponent rightFiber))
l3r4ReadBlockedOriginalMetadata {name} {key} {world} {error} {value} nameEq keyEq
  left right inputs leftCapital rightCapital uniqueLeft uniqueRight actor pair leftFiber rightFiber leftFound rightFound =
    (currentBirthMetadataAtPrefix name key world error value nameEq keyEq left left NoTransitions
      (currentBirthTraceAppendEmpty name key world error value left)
      (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
      (replayInitialEmpty (chainReplayCapital (capitalPremises leftCapital))) uniqueLeft
      actor (historyLeftStamp pair) (historyLeftBirth pair) leftFiber leftFound,
     currentBirthMetadataAtPrefix name key world error value nameEq keyEq right right NoTransitions
      (currentBirthTraceAppendEmpty name key world error value right)
      (replayAligned (chainReplayCapital (capitalPremises rightCapital)))
      (replayInitialEmpty (chainReplayCapital (capitalPremises rightCapital))) uniqueRight
      (renameForward (expectedBridgeBijection inputs) actor)
      (historyRightStamp pair) (historyRightBirth pair) rightFiber rightFound)
