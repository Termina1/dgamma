module DGamma.CP5L3R1UnilateralDomain

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R1BridgeDomain
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Left omission and right non-omission are read from the actual two canonical
||| schedules. Only their control path, not either accepted generation map,
||| turns the left omission into an ORIGINAL right missing lookup.
export
0 l3r1LeftOnlyOppositeMissing :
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
  Elem selected (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital))) ->
  Not (Elem (renameForward (expectedBridgeBijection sameInputs) selected)
    (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital)))) ->
  lookupFiber {name = name} {key = key} {value = value} {world = world}
    {error = error} @{nameEq} (renameForward (expectedBridgeBijection sameInputs) selected)
    (registry rightFinal) = Nothing
l3r1LeftOnlyOppositeMissing {name} {key} {world} {error} {value} {nameEq} {rightFinal} {sameInputs}
  {leftCapital} {rightCapital} replay bridge selected withdrawn outside =
    originalMissing
      (replace {p = \right => FiberControlMaybeRelated
        (lookupFiber {name = name} {key = key} {value = value} {world = world}
          {error = error} @{nameEq} (renameForward (expectedBridgeBijection sameInputs) selected)
          (registry rightFinal)) right}
        (l3r1ReplayBridgeMissingForward {sameInputs} {leftCapital} {rightCapital}
          replay bridge selected
          (endpointNamesWithdrawn (canonicalEndpoint (canonicalSchedule leftCapital)) selected withdrawn))
        (endpointControlsOutside (canonicalEndpoint (canonicalSchedule rightCapital))
          (renameForward (expectedBridgeBijection sameInputs) selected) outside))
  where
    0 originalMissing : {original : Maybe (Fiber name key value world error)} ->
      FiberControlMaybeRelated original
        (the (Maybe (Fiber name key value world error)) Nothing) ->
      original = Nothing
    originalMissing NoControlFibers = Refl
