module DGamma.CP5L3R2SharedPresentEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5L3R1ClassifiedBirth
import DGamma.CP5L3R1CurrentWithdrawal
import DGamma.CP5L3R1FirstDeletionChildless
import DGamma.CP5L3R1OuterEndpoint
import DGamma.CP5L3R1UnilateralPackets
import DGamma.CP5L3R2FirstSelectedPacket
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The additional domain condition is about original stamps, not inertness
||| or controls. It is demanded only when BOTH canonical omissions have
||| a physically PRESENT row on their own original endpoint.
public export
0 SharedPresentFirstSelection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) -> Type
SharedPresentFirstSelection {name} {key} {world} {error} {value} {nameEq} {leftFinal} {rightFinal}
  inputs leftCapital rightCapital =
  (actor : name) ->
  Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital))) ->
  Elem (renameForward (expectedBridgeBijection inputs) actor)
    (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital))) ->
  (leftFiber, rightFiber : Fiber name key value world error) ->
  lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} actor (registry leftFinal) = Just leftFiber ->
  lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} (renameForward (expectedBridgeBijection inputs) actor) (registry rightFinal) = Just rightFiber ->
  (((birth : Nat) -> Elem (MkRegistrationGeneration actor birth)
      (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule leftCapital))) ->
      Elem (MkRegistrationGeneration actor birth)
        (l3r1FirstDeletionGenerations (reductionDeletionDerivation (capitalReduction leftCapital)))),
   ((birth : Nat) -> Elem (MkRegistrationGeneration (renameForward (expectedBridgeBijection inputs) actor) birth)
      (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule rightCapital))) ->
      Elem (MkRegistrationGeneration (renameForward (expectedBridgeBijection inputs) actor) birth)
        (l3r1FirstDeletionGenerations (reductionDeletionDerivation (capitalReduction rightCapital)))))
