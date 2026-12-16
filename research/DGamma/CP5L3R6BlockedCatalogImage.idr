module DGamma.CP5L3R6BlockedCatalogImage

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingMetadata
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Compare the actual catalog outputs, not the tags. This is an exact
||| criterion for equality of the original closed child components, including
||| when distinct tags have the same catalog image.
export
0 l3r6BlockedCatalogImage :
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
  ( (0 images : registrationCatalog protocol (yieldTag (fst (l3r5BlockedClosingYield cell))) =
      registrationCatalog protocol (yieldTag (snd (l3r5BlockedClosingYield cell)))) ->
    fiberComponent (blockedLeftFiber cell) = fiberComponent (blockedRightFiber cell),
    (0 components : fiberComponent (blockedLeftFiber cell) = fiberComponent (blockedRightFiber cell)) ->
    registrationCatalog protocol (yieldTag (fst (l3r5BlockedClosingYield cell))) =
      registrationCatalog protocol (yieldTag (snd (l3r5BlockedClosingYield cell))))
l3r6BlockedCatalogImage cell =
  (\images => trans (cong snd (fst (l3r5BlockedClosingMetadata cell)))
    (trans (justInjective (trans (sym (catalogYieldsComponent (fst (l3r5BlockedClosingYield cell))))
      (trans images (catalogYieldsComponent (snd (l3r5BlockedClosingYield cell))))))
      (sym (cong snd (snd (l3r5BlockedClosingMetadata cell))))),
   \components => trans (catalogYieldsComponent (fst (l3r5BlockedClosingYield cell)))
    (trans (cong Just (trans (sym (cong snd (fst (l3r5BlockedClosingMetadata cell))))
      (trans components (cong snd (snd (l3r5BlockedClosingMetadata cell))))))
      (sym (catalogYieldsComponent (snd (l3r5BlockedClosingYield cell))))))
