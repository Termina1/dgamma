module DGamma.CP5L3R6BlockedYieldParentBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5L3R6YieldParentPrefixBirth
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The authentic catalog-yield observations at the two classified closed
||| births each select a parent Insert in that exact birth's native prefix.
export
0 l3r6BlockedYieldParentBirths :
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
  (LocatedActionOccurrence
    (OInsert (deletedParent (blockedLeftClosing cell))
      (fiberParent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell))))
      (fiberComponent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell)))))
    (beforeRegistration (deletedOccurrence (blockedLeftClosing cell))),
   LocatedActionOccurrence
    (OInsert (deletedParent (blockedRightClosing cell))
      (fiberParent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell))))
      (fiberComponent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell)))))
    (beforeRegistration (deletedOccurrence (blockedRightClosing cell))))
l3r6BlockedYieldParentBirths {nameEq} {keyEq} {leftCapital} {rightCapital} cell =
  (l3r6YieldParentPrefixBirth nameEq keyEq (deletedOccurrence (blockedLeftClosing cell))
    (fst (l3r5BlockedClosingYield cell))
    (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
    (replayInitialEmpty (chainReplayCapital (capitalPremises leftCapital))),
   l3r6YieldParentPrefixBirth nameEq keyEq (deletedOccurrence (blockedRightClosing cell))
    (snd (l3r5BlockedClosingYield cell))
    (replayAligned (chainReplayCapital (capitalPremises rightCapital)))
    (replayInitialEmpty (chainReplayCapital (capitalPremises rightCapital))))
