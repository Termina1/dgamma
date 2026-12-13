module DGamma.CP5L3R5BlockedOrdinary

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5L3R5BlockedInactivity
import DGamma.CP5L3R5BlockedParentRelation
import DGamma.CP5L3R5CatalogControl
import DGamma.CP5L3R5CleanInactiveRelated
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Successful observations at the exact original births suffice for the
||| ordinary alternative, even when either original still has a child.
export
0 l3r5BlockedOrdinary :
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
  (0 tags : yieldTag (fst (l3r5BlockedClosingYield cell)) = yieldTag (snd (l3r5BlockedClosingYield cell))) ->
  EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor
l3r5BlockedOrdinary {inputs} cell parents tags =
  case l3r5BlockedInactivity cell of
    (retirement, leftClean, rightClean, _, _) =>
      MkEndpointFiberRelatedModuloVestigial (Left (replace
        {p = \rows => MaybeFiberRelatedBy (expectedBridgeBijection inputs) (fst rows) (snd rows)}
        (sym (cong2 (,) (blockedLeftLookup cell) (blockedRightLookup cell)))
        (RenamedPresent (l3r5CleanInactiveRelated (expectedBridgeBijection inputs)
          (blockedLeftFiber cell) (blockedRightFiber cell) (l3r5CatalogControl cell tags)
          (fst (l3r5BlockedParentRelation cell) parents) retirement leftClean rightClean))))
