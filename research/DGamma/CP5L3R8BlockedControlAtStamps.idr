module DGamma.CP5L3R8BlockedControlAtStamps

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedRelationNecessary
import DGamma.CP5L3R8PairedDiscardControl
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Seed control descent only from the actual original blocked cell, at its
||| exact two current stamps rather than an arbitrary historical pair.
export
0 l3r8BlockedControlAtStamps :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor ->
  L3R8PairedDiscardControl name key world error value nameEq leftFinal rightFinal (expectedBridgeBijection inputs)
    (historyLeftStamp (blockedBirthPair cell)) (historyRightStamp (blockedBirthPair cell))
l3r8BlockedControlAtStamps {name} {key} {world} {error} {value} {nameEq} {leftFinal} {rightFinal} {inputs} cell row =
  MkL3R8PairedDiscardControl (blockedLeftFiber cell) (blockedRightFiber cell)
    (trans (cong (\owner => lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry leftFinal))
      (cong generationName (currentBirthStampExact (historyLeftBirth (blockedBirthPair cell))))) (blockedLeftLookup cell))
    (trans (cong (\owner => lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry rightFinal))
      (cong generationName (currentBirthStampExact (historyRightBirth (blockedBirthPair cell))))) (blockedRightLookup cell))
    (trans (cong (renameForward (expectedBridgeBijection inputs))
      (cong generationName (currentBirthStampExact (historyLeftBirth (blockedBirthPair cell)))))
      (sym (cong generationName (currentBirthStampExact (historyRightBirth (blockedBirthPair cell))))))
    (l3r5BlockedRelationNecessary cell row)
