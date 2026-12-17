module DGamma.CP5L3R5OriginalControlCase

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Fixed-map pointwise readback. A parent mismatch refutes this very
||| relation, whereas failure of the sufficient tag test is inconclusive.
public export
data L3R5OriginalControlCase :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (actor : name) -> Type where
  L3R5ControlRelated :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {protocol : RegistrationProtocol key value world error} ->
    {initial, leftFinal, rightFinal : SystemState name key value world error} ->
    {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
    {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
    {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
    {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
    {actor : name} ->
    (0 related : EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor) ->
    L3R5OriginalControlCase name key world error value nameEq keyEq inputs leftCapital rightCapital actor
  L3R5ControlParentMismatch :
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
    (0 mismatch : Not (renameForward (expectedBridgeBijection inputs) (deletedParent (blockedLeftClosing cell)) =
      deletedParent (blockedRightClosing cell))) ->
    (0 impossibleControl : EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor -> Void) ->
    L3R5OriginalControlCase name key world error value nameEq keyEq inputs leftCapital rightCapital actor
  L3R5ControlDifferentTags :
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
    (0 parents : renameForward (expectedBridgeBijection inputs) (deletedParent (blockedLeftClosing cell)) =
      deletedParent (blockedRightClosing cell)) ->
    (0 tags : Not (yieldTag (fst (l3r5BlockedClosingYield cell)) = yieldTag (snd (l3r5BlockedClosingYield cell)))) ->
    L3R5OriginalControlCase name key world error value nameEq keyEq inputs leftCapital rightCapital actor
