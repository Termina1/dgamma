module DGamma.CP5L3R8OpenOutputIffControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R8BlockedComponentControl
import DGamma.CP5L3R8OpenBlockedRow
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| For a returned unresolved row, the local relation is now equivalent
||| to ONE exact output equation. Parent pairing was proved already; a
||| higher-order component equality is still stronger than its finite shape.
export
0 l3r8OpenOutputIffControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  {0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)} ->
  {cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor} ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (unresolved : L3R8OpenBlockedRow name key world error value protocol nameEq keyEq inputs leftCapital rightCapital matched cell) ->
  ( ((deletedComponent (blockedLeftClosing cell) = deletedComponent (blockedRightClosing cell)) ->
      EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor),
    (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor ->
      deletedComponent (blockedLeftClosing cell) = deletedComponent (blockedRightClosing cell)))
l3r8OpenOutputIffControl {cell} uniqueL uniqueR unresolved =
  ( \outputs => fst (l3r8BlockedComponentControl uniqueL uniqueR cell) (openParentsPaired unresolved, outputs),
    \row => snd (snd (l3r8BlockedComponentControl uniqueL uniqueR cell) row))
