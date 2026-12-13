module DGamma.CP5L3R4SharedPresentPackets

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R1ClassifiedBirth
import DGamma.CP5L3R4ObservedVestigialPacket
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Shared withdrawals at two observed original rows. Read both actual
||| scanner stamps before assembling a bilateral packet; if childlessness
||| fails, report one actual original child (left first). Neither the scanner
||| nor canonical absence is treated as evidence of childlessness.
export
0 l3r4SharedPresentPackets :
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
  Either (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor)
    (Either
      (child : name ** fiber : Fiber name key value world error **
        (lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry leftFinal) = Just fiber,
         fiberParent fiber = ChildOf actor))
      (child : name ** fiber : Fiber name key value world error **
        (lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry rightFinal) = Just fiber,
         fiberParent fiber = ChildOf (renameForward (expectedBridgeBijection inputs) actor))))
l3r4SharedPresentPackets {name} {key} {world} {error} {value} nameEq keyEq protocol
  left right inputs leftCapital rightCapital uniqueLeft uniqueRight scanner actor leftIn rightIn
  leftFiber rightFiber leftFound rightFound =
    case l3r1LeftPresentAtDiscardedBirth name key world error value nameEq keyEq protocol left right inputs
      leftCapital rightCapital scanner uniqueLeft actor leftIn leftFiber leftFound of
      (leftBirth ** (leftCurrent, leftDiscarded)) =>
        case l3r1RightPresentAtDiscardedBirth name key world error value nameEq keyEq protocol left right inputs
          leftCapital rightCapital scanner uniqueRight (renameForward (expectedBridgeBijection inputs) actor)
            rightIn rightFiber rightFound of
          (rightBirth ** (rightCurrent, rightDiscarded)) =>
            case l3r4TryOriginalVestigialPacket nameEq keyEq leftCapital actor leftIn leftFiber leftFound
              (MkRegistrationGeneration actor leftBirth) leftCurrent leftDiscarded of
              Right child => Right (Left child)
              Left leftPacket =>
                case l3r4TryOriginalVestigialPacket nameEq keyEq rightCapital
                  (renameForward (expectedBridgeBijection inputs) actor) rightIn rightFiber rightFound
                  (MkRegistrationGeneration (renameForward (expectedBridgeBijection inputs) actor) rightBirth)
                  rightCurrent rightDiscarded of
                  Right child => Right (Right child)
                  Left rightPacket => Left (MkEndpointFiberRelatedModuloVestigial (Right (Right (Right (leftPacket, rightPacket)))))
