module DGamma.CP5L3R8ObservedSameParentProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5L3R8BlockedCursorAccount
import DGamma.CP5L3R8ClosedCursorPlacement
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Both provenance observations read the identical original parent row at
||| the classified Insert. Transport component agreement through those
||| lookups instead of identifying provenance packets as proof tokens.
export
0 l3r8ObservedSameParentProgram :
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
  (observed : L3R8BlockedCursorAccount name key world error value protocol nameEq keyEq inputs leftCapital rightCapital matched cell) ->
  (0 same : fiberComponent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell))) =
    fiberComponent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell)))) ->
  fiberComponent (parentFiberAtYield (locatedYield (leftPlacement observed))) =
    fiberComponent (parentFiberAtYield (locatedYield (rightPlacement observed)))
l3r8ObservedSameParentProgram {cell} observed same =
  trans (cong fiberComponent (justInjective (trans (sym (parentFoundAtYield (locatedYield (leftPlacement observed))))
    (parentFoundAtYield (fst (l3r5BlockedClosingYield cell))))))
    (trans same (cong fiberComponent (justInjective (trans (sym (parentFoundAtYield (snd (l3r5BlockedClosingYield cell))))
      (parentFoundAtYield (locatedYield (rightPlacement observed)))))))
