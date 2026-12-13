module DGamma.CP5L3R5BlockedClosingMetadata

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5ClassifiedBirthMetadata
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Link each original runtime fiber to the exact occurrence selected on
||| its own side. Neither link compares two different traces.
export
0 l3r5BlockedClosingMetadata :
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
  ((fiberParent (blockedLeftFiber cell), fiberComponent (blockedLeftFiber cell)) =
    (ChildOf (deletedParent (blockedLeftClosing cell)), deletedComponent (blockedLeftClosing cell)),
   (fiberParent (blockedRightFiber cell), fiberComponent (blockedRightFiber cell)) =
    (ChildOf (deletedParent (blockedRightClosing cell)), deletedComponent (blockedRightClosing cell)))
l3r5BlockedClosingMetadata cell =
  (trans (sym (blockedLeftMetadata cell)) (l3r5ClassifiedBirthMetadata
    (historyLeftBirth (blockedBirthPair cell)) (blockedLeftClosing cell)),
   trans (sym (blockedRightMetadata cell)) (l3r5ClassifiedBirthMetadata
    (historyRightBirth (blockedBirthPair cell)) (blockedRightClosing cell)))
