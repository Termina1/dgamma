module DGamma.CP5L3R8AssessedRowDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R8OpenBlockedRow
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Demand left by the refined native checker: unit for a proved row,
||| Void for an actual global conflict, exact output equality otherwise.
||| There is no untested parent-map premise in this residual.
public export
0 L3R8AssessedRowDemand :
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
  Either
    (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor)
    (Either
      (Not (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)))
      (L3R8OpenBlockedRow name key world error value protocol nameEq keyEq inputs leftCapital rightCapital matched cell)) -> Type
L3R8AssessedRowDemand (Left _) = ()
L3R8AssessedRowDemand (Right (Left _)) = Void
L3R8AssessedRowDemand {cell} (Right (Right _)) = deletedComponent (blockedLeftClosing cell) = deletedComponent (blockedRightClosing cell)
