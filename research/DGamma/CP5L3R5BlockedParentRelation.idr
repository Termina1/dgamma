module DGamma.CP5L3R5BlockedParentRelation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingMetadata
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Normalize ParentRelatedBy at the actual original rows. This exposes
||| precisely one raw equality at the fixed map; it is not guessed.
export
0 l3r5BlockedParentRelation :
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
  ((renameForward (expectedBridgeBijection inputs) (deletedParent (blockedLeftClosing cell)) =
      deletedParent (blockedRightClosing cell)) ->
    ParentRelatedBy (expectedBridgeBijection inputs) (fiberParent (blockedLeftFiber cell)) (fiberParent (blockedRightFiber cell)),
   ParentRelatedBy (expectedBridgeBijection inputs) (fiberParent (blockedLeftFiber cell)) (fiberParent (blockedRightFiber cell)) ->
    (renameForward (expectedBridgeBijection inputs) (deletedParent (blockedLeftClosing cell)) =
      deletedParent (blockedRightClosing cell)))
l3r5BlockedParentRelation {name} {inputs} cell =
  (\agrees => replace {p = \parents => ParentRelatedBy (expectedBridgeBijection inputs) (fst parents) (snd parents)}
      (sym parentPair) (ChildrenRelated agrees),
   \related => childNames (replace {p = \parents => ParentRelatedBy (expectedBridgeBijection inputs) (fst parents) (snd parents)}
      parentPair related))
  where
    0 parentPair : (fiberParent (blockedLeftFiber cell), fiberParent (blockedRightFiber cell)) =
      (ChildOf (deletedParent (blockedLeftClosing cell)), ChildOf (deletedParent (blockedRightClosing cell)))
    parentPair = cong2 (,) (cong fst (fst (l3r5BlockedClosingMetadata cell))) (cong fst (snd (l3r5BlockedClosingMetadata cell)))

    0 childNames : {lhs, rhs : name} -> ParentRelatedBy (expectedBridgeBijection inputs) (ChildOf lhs) (ChildOf rhs) ->
      renameForward (expectedBridgeBijection inputs) lhs = rhs
    childNames (ChildrenRelated exact) = exact
