module DGamma.CP5L3R4BlockedCurrentBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R1ClassifiedBirth
import DGamma.CP5L3R4ChildExcludesVestigial
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| In the blocked shared-present cell, a real child rules out one side of
||| the accepted current map's disjunction. Read the resulting original
||| birth pair at the fixed names and actual accepted generation coordinates.
||| This pairs stamps, not components or matched surviving registrations.
export
0 l3r4BlockedCurrentBirths :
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
  O20HistoryBirthPair name key world error value (generatedGenerationBijection inputs) left right
    actor (renameForward (expectedBridgeBijection inputs) actor)
l3r4BlockedCurrentBirths {name} {key} {world} {error} {value} nameEq keyEq protocol
  left right inputs leftCapital rightCapital uniqueLeft uniqueRight scanner actor leftIn rightIn
  leftFiber rightFiber leftFound rightFound blocked =
    case blocked of
      Left (child ** fiber ** (found, parentAt)) =>
        case l3r1LeftPresentAtDiscardedBirth name key world error value nameEq keyEq protocol left right inputs
          leftCapital rightCapital scanner uniqueLeft actor leftIn leftFiber leftFound of
          (birth ** (current, discarded)) =>
            case leftCurrentGenerationMapped (endpointRenaming inputs) actor (MkRegistrationGeneration actor birth) current of
              Left packet => void (l3r4ChildExcludesVestigial nameEq keyEq actor child fiber found parentAt packet)
              Right paired => o20HistoryCurrentPacket nameEq left right (generatedGenerationBijection inputs)
                (generatedRegistrationTree inputs) actor (renameForward (expectedBridgeBijection inputs) actor)
                (MkRegistrationGeneration actor birth) current paired
      Right (child ** fiber ** (found, parentAt)) =>
        case l3r1RightPresentAtDiscardedBirth name key world error value nameEq keyEq protocol left right inputs
          leftCapital rightCapital scanner uniqueRight (renameForward (expectedBridgeBijection inputs) actor)
          rightIn rightFiber rightFound of
          (birth ** (current, discarded)) =>
            case rightCurrentGenerationMapped (endpointRenaming inputs)
              (renameForward (expectedBridgeBijection inputs) actor)
              (MkRegistrationGeneration (renameForward (expectedBridgeBijection inputs) actor) birth) current of
              Left packet => void (l3r4ChildExcludesVestigial nameEq keyEq
                (renameForward (expectedBridgeBijection inputs) actor) child fiber found parentAt packet)
              Right (leftStamp ** (mappedBack, leftCurrent)) =>
                o20HistoryCurrentPair nameEq left right (generatedGenerationBijection inputs)
                  (generatedRegistrationTree inputs) actor (renameForward (expectedBridgeBijection inputs) actor) leftStamp
                  (MkRegistrationGeneration (renameForward (expectedBridgeBijection inputs) actor) birth)
                  (trans (sym (cong (\nameAt => lookupCurrentGeneration @{nameEq} nameAt
                    (leftFinalGenerations (generatedRegistrationTree inputs)))
                    (renameLeftInverse (expectedBridgeBijection inputs) actor))) leftCurrent)
                  current
                  (trans (sym (cong (generationForward (generatedGenerationBijection inputs)) mappedBack))
                    (generationRightInverse (generatedGenerationBijection inputs)
                      (MkRegistrationGeneration (renameForward (expectedBridgeBijection inputs) actor) birth)))
