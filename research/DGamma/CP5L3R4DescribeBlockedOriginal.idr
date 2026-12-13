module DGamma.CP5L3R4DescribeBlockedOriginal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4BlockedCurrentBirths
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R4BlockedOriginalMetadata
import DGamma.CP5L3R4CurrentClosedBirth
import DGamma.CP5L3R4ClosedBirthNotRetained
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Assemble the complete diagnostic on the actual blocked cell. Each
||| closure belongs to its own original current stamp. The record carries
||| no unproved connective between the two runtime fibers.
export
0 l3r4DescribeBlockedOriginal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (0 uniqueLeft : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueRight : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 scanner : AcceptedDeletionScannerCapital name key world error value protocol nameEq keyEq
    left right inputs leftCapital rightCapital) ->
  (actor : name) ->
  (0 leftIn : Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital)))) ->
  (0 rightIn : Elem (renameForward (expectedBridgeBijection inputs) actor)
    (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital)))) ->
  (leftFiber, rightFiber : Fiber name key value world error) ->
  (0 leftFound : lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry leftFinal) = Just leftFiber) ->
  (0 rightFound : lookupFiber {name} {key} {value} {world} {error} @{nameEq}
    (renameForward (expectedBridgeBijection inputs) actor) (registry rightFinal) = Just rightFiber) ->
  (0 blocked : Either
    (child : name ** fiber : Fiber name key value world error **
      (lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry leftFinal) = Just fiber,
       fiberParent fiber = ChildOf actor))
    (child : name ** fiber : Fiber name key value world error **
      (lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry rightFinal) = Just fiber,
       fiberParent fiber = ChildOf (renameForward (expectedBridgeBijection inputs) actor)))) ->
  BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor
l3r4DescribeBlockedOriginal {name} {key} {world} {error} {value} nameEq keyEq protocol
  left right inputs leftCapital rightCapital uniqueLeft uniqueRight scanner actor leftIn rightIn
  leftFiber rightFiber leftFound rightFound blocked =
    attach (l3r4BlockedCurrentBirths nameEq keyEq protocol left right inputs leftCapital rightCapital
      uniqueLeft uniqueRight scanner actor leftIn rightIn leftFiber rightFiber leftFound rightFound blocked)
  where
    0 describe : (pair : O20HistoryBirthPair name key world error value (generatedGenerationBijection inputs) left right
      actor (renameForward (expectedBridgeBijection inputs) actor)) ->
      (0 metadata : ((currentBirthParent (historyLeftBirth pair), currentBirthComponent (historyLeftBirth pair)) =
        (fiberParent leftFiber, fiberComponent leftFiber),
        (currentBirthParent (historyRightBirth pair), currentBirthComponent (historyRightBirth pair)) =
        (fiberParent rightFiber, fiberComponent rightFiber))) ->
      (leftClosed : DeletedGenerationClassification name key world error value nameEq left (historyLeftStamp pair)) ->
      (rightClosed : DeletedGenerationClassification name key world error value nameEq right (historyRightStamp pair)) ->
      BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor
    describe pair (leftMetadata, rightMetadata) leftClosed rightClosed =
      MkBlockedSharedOriginalCell leftIn rightIn leftFiber rightFiber leftFound rightFound blocked pair leftMetadata rightMetadata
        leftClosed rightClosed (l3r4ClosedBirthNotRetained leftClosed) (l3r4ClosedBirthNotRetained rightClosed)

    0 attach : O20HistoryBirthPair name key world error value (generatedGenerationBijection inputs) left right
      actor (renameForward (expectedBridgeBijection inputs) actor) ->
      BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor
    attach pair = describe pair
      (l3r4ReadBlockedOriginalMetadata nameEq keyEq left right inputs leftCapital rightCapital uniqueLeft uniqueRight
        actor pair leftFiber rightFiber leftFound rightFound)
      (l3r4CurrentClosedBirth nameEq keyEq leftCapital uniqueLeft actor leftIn (historyLeftStamp pair) (historyLeftBirth pair))
      (l3r4CurrentClosedBirth nameEq keyEq rightCapital uniqueRight (renameForward (expectedBridgeBijection inputs) actor)
        rightIn (historyRightStamp pair) (historyRightBirth pair))
