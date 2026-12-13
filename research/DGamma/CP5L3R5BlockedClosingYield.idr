module DGamma.CP5L3R5BlockedClosingYield

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5LocatedYield
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the two actual source programs, iterator steps, ranks and catalog
||| tags at the classified original insertion cuts. No equality is asserted.
export
0 l3r5BlockedClosingYield :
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
  (ParentRegistrationYield protocol nameEq (deletedParent (blockedLeftClosing cell))
    (deletedComponent (blockedLeftClosing cell)) (registrationBefore (deletedOccurrence (blockedLeftClosing cell))),
   ParentRegistrationYield protocol nameEq (deletedParent (blockedRightClosing cell))
    (deletedComponent (blockedRightClosing cell)) (registrationBefore (deletedOccurrence (blockedRightClosing cell))))
l3r5BlockedClosingYield {nameEq} {protocol} {leftCapital} {rightCapital} cell =
  (l3r5LocatedYield protocol nameEq (deletedOccurrence (blockedLeftClosing cell))
    (replayProvenance (chainReplayCapital (capitalPremises leftCapital))),
   l3r5LocatedYield protocol nameEq (deletedOccurrence (blockedRightClosing cell))
    (replayProvenance (chainReplayCapital (capitalPremises rightCapital))))
