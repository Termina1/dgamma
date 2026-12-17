module DGamma.CP5L3R5CatalogControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingMetadata
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Catalog determinism on the two extracted original tags. This is only a
||| sufficient test: distinct tags do not establish component inequality.
export
0 l3r5CatalogControl :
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
  (0 tags : yieldTag (fst (l3r5BlockedClosingYield cell)) = yieldTag (snd (l3r5BlockedClosingYield cell))) ->
  fiberComponent (blockedLeftFiber cell) = fiberComponent (blockedRightFiber cell)
l3r5CatalogControl {protocol} cell tags =
  trans (cong snd (fst (l3r5BlockedClosingMetadata cell)))
    (trans (justInjective (trans (sym (catalogYieldsComponent (fst (l3r5BlockedClosingYield cell))))
      (trans (cong (registrationCatalog protocol) tags) (catalogYieldsComponent (snd (l3r5BlockedClosingYield cell))))))
      (sym (cong snd (snd (l3r5BlockedClosingMetadata cell)))))
