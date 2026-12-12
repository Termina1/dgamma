module DGamma.CP5L3R1BridgeDomain

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R1Withdrawal
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the actual indexed replay and sealed bridge controls at this actor.
||| No equality between replayed and canonical state or generation maps is used.
export
0 l3r1ReplayBridgeMissingForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal, replayedFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {sameInputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {replayedTrace : Transitions initial replayedFinal} ->
  {occurrences : ActionRegistrationReplayCorrespondence name key world error value
    (canonicalTrace (canonicalSchedule leftCapital)) replayedTrace} ->
  (replay : RelationalReplayEndpoint name key world error value nameEq keyEq
    (canonicalFinal (canonicalSchedule leftCapital)) replayedFinal) ->
  (bridge : ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq
    left right sameInputs leftCapital replayedTrace occurrences rightCapital) ->
  (selected : name) ->
  WithdrawnNameResult nameEq selected leftFinal (canonicalFinal (canonicalSchedule leftCapital)) ->
  lookupFiber {name = name} {key = key} {value = value} {world = world}
    {error = error} @{nameEq} (renameForward (expectedBridgeBijection sameInputs) selected)
    (registry (canonicalFinal (canonicalSchedule rightCapital))) = Nothing
l3r1ReplayBridgeMissingForward {name} {key} {world} {error} {value} {sameInputs}
  replay bridge selected withdrawn =
    throughControls (expectedBridgeBijection sameInputs)
      (l3r1WithdrawnCanonicalMissing withdrawn)
      (controlPointwise (replayedControls replay) selected)
      (replayBridgeControls bridge selected)
  where
    0 throughControls : (renaming : NameBijection name) ->
      {source, middle, target : Maybe (Fiber name key value world error)} ->
      source = Nothing -> FiberControlMaybeRelated source middle ->
      MaybeFiberRelatedBy renaming middle target -> target = Nothing
    throughControls _ Refl NoControlFibers RenamedAbsent = Refl
