module DGamma.CP5L3R41ForwardCriterionNecessity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R37ForwardBirthCoordinate
import DGamma.CP5L3R40ForwardBirthNecessity
import DGamma.CP5L3R40ReadReturnedOrdinary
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
0 l3r41ForwardCriterionNecessity :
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
  lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endL) = Just cell ->
  (parent : name) -> fiberParent cell = ChildOf parent ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL) ->
  L3R41GeneratedStaticCriterion inputs actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
l3r41ForwardCriterionNecessity inputs result alignedL alignedR actor stamp atSource cell found parent owned ordinary =
  case l3r40ForwardBirthNecessity inputs result alignedL alignedR actor stamp atSource cell found parent owned ordinary of
    pair => case l3r40ReadReturnedOrdinary inputs result actor cell found ordinary of
      (peer ** (peerFound, related)) => l3r41RequireGeneratedStatic inputs alignedL alignedR
        (sourceInsertion pair) (peerInsertion pair) (trans atSource (cong Just (sourceInsertionStamp pair)))
        (peerInsertionCurrent pair)
        (trans (cong (generationForward (generatedGenerationBijection inputs)) (sym (sourceInsertionStamp pair)))
          (l3r37ForwardBirthCoordinate inputs actor stamp atSource ordinary pair))
        cell found peer peerFound related
