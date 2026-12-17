module DGamma.CP5L3R41BackwardCriterionNecessity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R37BackwardBirthCoordinate
import DGamma.CP5L3R41BackwardBirthNecessity
import DGamma.CP5L3R41ReadReturnedBackward
import DGamma.CP5L3R41GeneratedStaticCriterion
import DGamma.CP5L3R41RequireGeneratedStatic
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity of the joint static criterion, read at an actual ordinary
||| generated query. Both original birth coordinates come from the result's
||| true peer lookup and the input's exact current-stamp map.
public export
0 l3r41BackwardCriterionNecessity :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
    (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs)) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endR) = Just cell ->
  (parent : name) -> fiberParent cell = ChildOf parent ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (rightFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR) ->
  L3R41GeneratedStaticCriterion inputs (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) actor
l3r41BackwardCriterionNecessity inputs result alignedL alignedR actor stamp atSource cell found parent owned ordinary =
  case l3r41BackwardBirthNecessity inputs result alignedL alignedR actor stamp atSource cell found parent owned ordinary of
    pair => case l3r41ReadReturnedBackward inputs result actor cell found ordinary of
      (peer ** (peerFound, related)) => l3r41RequireGeneratedStatic inputs alignedL alignedR
        (peerInsertion pair) (sourceInsertion pair) (peerInsertionCurrent pair)
        (trans atSource (cong Just (sourceInsertionStamp pair)))
        (trans (cong (generationForward (generatedGenerationBijection inputs))
          (sym (l3r37BackwardBirthCoordinate inputs actor stamp atSource ordinary pair)))
          (trans (generationRightInverse (generatedGenerationBijection inputs) stamp) (sourceInsertionStamp pair)))
        peer peerFound cell found related
