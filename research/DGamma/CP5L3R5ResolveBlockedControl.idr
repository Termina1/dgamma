module DGamma.CP5L3R5ResolveBlockedControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5L3R5BlockedOrdinary
import DGamma.CP5L3R5BlockedParentRelation
import DGamma.CP5L3R5BlockedRelationNecessary
import DGamma.CP5L3R5FiberRelationMetadata
import DGamma.CP5L3R5OriginalControlCase
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the actual fixed-map parents and original yield tags. Neither
||| positive match is a caller premise. Tag inequality is not a refutation.
export
0 l3r5ResolveBlockedControl :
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
  L3R5OriginalControlCase name key world error value nameEq keyEq inputs leftCapital rightCapital actor
l3r5ResolveBlockedControl {nameEq} {inputs} cell =
  case decEq @{nameEq} (renameForward (expectedBridgeBijection inputs) (deletedParent (blockedLeftClosing cell)))
    (deletedParent (blockedRightClosing cell)) of
    No mismatch => L3R5ControlParentMismatch cell mismatch
      (\endpoint => mismatch (snd (l3r5BlockedParentRelation cell)
        (snd (l3r5FiberRelationMetadata (l3r5BlockedRelationNecessary cell endpoint)))))
    Yes parents =>
      case decEq @{%search} (yieldTag (fst (l3r5BlockedClosingYield cell))) (yieldTag (snd (l3r5BlockedClosingYield cell))) of
        Yes tags => L3R5ControlRelated (l3r5BlockedOrdinary cell parents tags)
        No different => L3R5ControlDifferentTags cell parents different
