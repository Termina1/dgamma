module DGamma.CP5L3R6ClosedYieldRankTest

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5L3R6OriginalClosedCatalogObstruction
import DGamma.CP5L3R6CatalogImagePreservesYieldRank
import DGamma.CP5L3R6BlockedDiscardOrigins
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A real comparison of ORIGINAL native child ranks, without a component
||| equality procedure. Equal ranks deliberately leave the question open.
export
0 l3r6ClosedYieldRankTest :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  Either (childRegistrationRank (fst (l3r5BlockedClosingYield cell)) =
    childRegistrationRank (snd (l3r5BlockedClosingYield cell)))
    (Not (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)))
l3r6ClosedYieldRankTest {nameEq} {protocol} leftUnique rightUnique cell =
  case decEq @{the (DecEq Nat) %search} (childRegistrationRank (fst (l3r5BlockedClosingYield cell)))
    (childRegistrationRank (snd (l3r5BlockedClosingYield cell))) of
    Yes same => Left same
    No different => Right (l3r6OriginalClosedCatalogObstruction leftUnique rightUnique cell
      (\images => different (l3r6CatalogImagePreservesYieldRank protocol nameEq
        (fst (l3r5BlockedClosingYield cell)) (snd (l3r5BlockedClosingYield cell)) images)))
