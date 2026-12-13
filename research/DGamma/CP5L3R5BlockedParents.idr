module DGamma.CP5L3R5BlockedParents

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4Support
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingMetadata
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Both actual classified parents remain in their original registries.
||| The checked rank invariant also ties each strict edge to these rows.
export
0 l3r5BlockedParents :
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
  (ParentRankWitness protocol nameEq leftFinal (deletedParent (blockedLeftClosing cell)) actor (blockedLeftFiber cell),
   ParentRankWitness protocol nameEq rightFinal (deletedParent (blockedRightClosing cell))
     (renameForward (expectedBridgeBijection inputs) actor) (blockedRightFiber cell))
l3r5BlockedParents {inputs} {leftCapital} {rightCapital} {actor} cell =
  (replayParentRanksIncrease (chainReplayCapital (capitalPremises leftCapital))
    (deletedParent (blockedLeftClosing cell)) actor (blockedLeftFiber cell) (blockedLeftLookup cell)
    (cong fst (fst (l3r5BlockedClosingMetadata cell))),
   replayParentRanksIncrease (chainReplayCapital (capitalPremises rightCapital))
    (deletedParent (blockedRightClosing cell)) (renameForward (expectedBridgeBijection inputs) actor)
    (blockedRightFiber cell) (blockedRightLookup cell) (cong fst (snd (l3r5BlockedClosingMetadata cell))))
