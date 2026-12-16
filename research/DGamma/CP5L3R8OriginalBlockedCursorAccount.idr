module DGamma.CP5L3R8OriginalBlockedCursorAccount

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R8BlockedA9Placed
import DGamma.CP5L3R8BlockedCursorAccount
import DGamma.CP5L3R8ClosedCursorPlacement
import DGamma.CP5L3R8OriginalClosedCursorPlacement
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Build the whole native account; neither placement nor either output
||| cursor is a caller premise.
export
0 l3r8OriginalBlockedCursorAccount :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  L3R8BlockedCursorAccount name key world error value protocol nameEq keyEq inputs leftCapital rightCapital matched cell
l3r8OriginalBlockedCursorAccount {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol}
  {left} {right} {leftCapital} {rightCapital} unique matched cell =
  MkL3R8BlockedCursorAccount sourceLeft
    (l3r8OriginalClosedCursorPlacement nameEq keyEq protocol right (capitalPremises rightCapital) (blockedRightClosing cell))
    (l3r8BlockedA9Placed unique matched cell sourceLeft)
  where
    0 sourceLeft : L3R8ClosedCursorPlacement name key world error value protocol nameEq keyEq left
      (historyLeftStamp (blockedBirthPair cell)) (blockedLeftClosing cell)
    sourceLeft = l3r8OriginalClosedCursorPlacement nameEq keyEq protocol left (capitalPremises leftCapital) (blockedLeftClosing cell)
