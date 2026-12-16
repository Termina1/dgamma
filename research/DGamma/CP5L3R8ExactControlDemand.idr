module DGamma.CP5L3R8ExactControlDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R6BlockedDiscardOrigins
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The two exact semantic equations at a blocked original row. Ordinary
||| rows from the original readback require no separate witness.
public export
0 L3R8ExactControlDemand :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  Either
    (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor)
    (BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  Type
L3R8ExactControlDemand (Left _) = ()
L3R8ExactControlDemand {inputs} (Right cell) =
  ( generationForward (generatedGenerationBijection inputs)
      (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell)))) =
      activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell))),
    deletedComponent (blockedLeftClosing cell) = deletedComponent (blockedRightClosing cell))
