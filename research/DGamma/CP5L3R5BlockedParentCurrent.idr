module DGamma.CP5L3R5BlockedParentCurrent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4Support
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingMetadata
import DGamma.CP5L3R5BlockedParents
import DGamma.CP5L3R5ChildForcesParentCurrent
import DGamma.CP5L3R5CurrentImageIdentity
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the two actual parent stamps and the accepted image of the left
||| parent. Agreement of the two right coordinates is exactly the missing
||| parent equality, not a consequence of matching the children's stamps.
export
0 l3r5BlockedParentCurrent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  (leftStamp : RegistrationGeneration name ** rightStamp : RegistrationGeneration name **
    (lookupCurrentGeneration @{nameEq} (deletedParent (blockedLeftClosing cell))
      (leftFinalGenerations (generatedRegistrationTree inputs)) = Just leftStamp,
     lookupCurrentGeneration @{nameEq} (deletedParent (blockedRightClosing cell))
      (rightFinalGenerations (generatedRegistrationTree inputs)) = Just rightStamp,
     lookupCurrentGeneration @{nameEq}
      (renameForward (expectedBridgeBijection inputs) (deletedParent (blockedLeftClosing cell)))
      (rightFinalGenerations (generatedRegistrationTree inputs)) =
        Just (generationForward (generatedGenerationBijection inputs) leftStamp),
     ((generationForward (generatedGenerationBijection inputs) leftStamp = rightStamp) ->
      (renameForward (expectedBridgeBijection inputs) (deletedParent (blockedLeftClosing cell)) =
        deletedParent (blockedRightClosing cell))),
     ((renameForward (expectedBridgeBijection inputs) (deletedParent (blockedLeftClosing cell)) =
        deletedParent (blockedRightClosing cell)) ->
      (generationForward (generatedGenerationBijection inputs) leftStamp = rightStamp))))
l3r5BlockedParentCurrent {name} {key} {world} {error} {value} {nameEq} {keyEq}
  {left} {right} {inputs} {leftCapital} {rightCapital} {actor} cell =
  case l3r5BlockedParents cell of
    (leftParent, rightParent) =>
      case acceptedLeftEndpointCurrent name key world error value nameEq keyEq left right
        (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)
        (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
        (replayInitialEmpty (chainReplayCapital (capitalPremises leftCapital)))
        (deletedParent (blockedLeftClosing cell)) (parentFiber leftParent) (parentFound leftParent) of
        (leftStamp ** leftCurrent) =>
          case acceptedRightEndpointCurrent name key world error value nameEq keyEq left right
            (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)
            (replayAligned (chainReplayCapital (capitalPremises rightCapital)))
            (replayInitialEmpty (chainReplayCapital (capitalPremises rightCapital)))
            (deletedParent (blockedRightClosing cell)) (parentFiber rightParent) (parentFound rightParent) of
            (rightStamp ** rightCurrent) =>
              case l3r5ChildForcesParentCurrent inputs (deletedParent (blockedLeftClosing cell))
                actor (blockedLeftFiber cell) (blockedLeftLookup cell)
                (cong fst (fst (l3r5BlockedClosingMetadata cell))) leftStamp leftCurrent of
                (image ** (mapped, imageCurrent)) =>
                  case l3r5CurrentImageIdentity nameEq left right
                    (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)
                    (renameForward (expectedBridgeBijection inputs) (deletedParent (blockedLeftClosing cell)))
                    (deletedParent (blockedRightClosing cell)) image rightStamp imageCurrent rightCurrent of
                    (sameName, sameStamp) =>
                      (leftStamp ** rightStamp ** (leftCurrent, rightCurrent, trans imageCurrent (cong Just (sym mapped)),
                        \same => sameName (trans (sym mapped) same),
                        \same => trans mapped (sameStamp same)))
