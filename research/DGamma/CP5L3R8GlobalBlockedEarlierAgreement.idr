module DGamma.CP5L3R8GlobalBlockedEarlierAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R6BlockedDiscardOrigins
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R7BlockedActivationDescent
import DGamma.CP5L3R8AncestryAgreement
import DGamma.CP5L3R8BlockedControlAtStamps
import DGamma.CP5L3R8DiscardAncestry
import DGamma.CP5L3R8DiscardCut
import DGamma.CP5L3R8GlobalAncestryAgreement
import DGamma.CP5L3R8GlobalDiscardParentStep
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A contradiction anywhere in the earlier ancestry refutes GLOBAL original
||| endpoint equivalence for this fixed map. The original blocked row alone
||| does not suffice: each control step consumes a further endpoint row.
export
0 l3r8GlobalBlockedEarlierAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  (earlier : L3R8DiscardAncestry name key world error value nameEq left right (generatedGenerationBijection inputs)
    (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell))))
    (activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell))))) ->
  (0 result : SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)) ->
  L3R8AncestryAgreement earlier
l3r8GlobalBlockedEarlierAgreement {nameEq} {keyEq} {left} {right} {inputs} {leftCapital} {rightCapital} {actor}
  uniqueL uniqueR cell earlier result =
  case l3r7BlockedActivationDescent uniqueL uniqueR cell of
    (strictL, strictR) =>
      l3r8GlobalAncestryAgreement inputs (capitalPremises leftCapital) (capitalPremises rightCapital)
        uniqueL uniqueR (controlsModuloVestigial result) earlier
        (l3r8GlobalDiscardParentStep nameEq keyEq left right (expectedBridgeBijection inputs)
          (capitalPremises leftCapital) (capitalPremises rightCapital) uniqueL uniqueR (controlsModuloVestigial result)
          (MkL3R8DiscardCut (blockedLeftClosing cell) (fst (l3r6BlockedDiscardOrigins cell)) strictL)
          (MkL3R8DiscardCut (blockedRightClosing cell) (snd (l3r6BlockedDiscardOrigins cell)) strictR)
          (l3r8BlockedControlAtStamps cell (controlsModuloVestigial result actor)))
