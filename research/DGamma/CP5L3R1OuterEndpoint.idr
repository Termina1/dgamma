module DGamma.CP5L3R1OuterEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Outside both actual withdrawal lists, compose all four control legs.
||| Components stay shared, whereas parent names and providers cross only the
||| sealed bridge. No equality of tables, functions or whole states is needed.
export
0 l3r1OutsideBothControls :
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
  Not (Elem selected (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital)))) ->
  Not (Elem (renameForward (expectedBridgeBijection sameInputs) selected)
    (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital)))) ->
  MaybeFiberRelatedBy (expectedBridgeBijection sameInputs)
    (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} selected (registry leftFinal))
    (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} (renameForward (expectedBridgeBijection sameInputs) selected) (registry rightFinal))
l3r1OutsideBothControls {name} {key} {world} {error} {value} {sameInputs}
  {leftCapital} {rightCapital} replay bridge selected leftOutside rightOutside =
    afterBridge (expectedBridgeBijection sameInputs)
      (beforeBridge (expectedBridgeBijection sameInputs)
        (fiberControlMaybeTransitive
          (endpointControlsOutside (canonicalEndpoint (canonicalSchedule leftCapital)) selected leftOutside)
          (controlPointwise (replayedControls replay) selected))
        (replayBridgeControls bridge selected))
      (fiberControlMaybeSymmetric
        (endpointControlsOutside (canonicalEndpoint (canonicalSchedule rightCapital))
          (renameForward (expectedBridgeBijection sameInputs) selected) rightOutside))
  where
    0 earlierParent : {a, b, c : Parent name} -> (renaming : NameBijection name) ->
      a = b -> ParentRelatedBy renaming b c -> ParentRelatedBy renaming a c
    earlierParent _ Refl related = related

    0 laterParent : {a, b, c : Parent name} -> (renaming : NameBijection name) ->
      ParentRelatedBy renaming a b -> b = c -> ParentRelatedBy renaming a c
    laterParent _ related Refl = related

    0 earlierLifecycle : {deps : List key} -> {provision : CoeffectSpec key} ->
      {a, b, c : Lifecycle key value world error name deps provision} ->
      (renaming : NameBijection name) -> LifecycleControlRelated a b ->
      LifecycleRelatedBy renaming b c -> LifecycleRelatedBy renaming a c
    earlierLifecycle _ (InactiveControls x) (RenamedInactive y) = RenamedInactive (trans x y)
    earlierLifecycle renaming (ReloadingControls remaining accum seen) (RenamedReloading nextRemaining nextAccum nextSeen) =
      RenamedReloading (trans remaining nextRemaining)
        (\input => localStateRuntimeTransitive (accum input) (nextAccum input))
        (trans (cong (map (renameForward renaming) . viewProviders) seen) nextSeen)
    earlierLifecycle renaming (ActiveControls accum seen) (RenamedActive nextAccum nextSeen) =
      RenamedActive {error = error}
        (\input => localStateRuntimeTransitive (accum input) (nextAccum input))
        (trans (cong (map (renameForward renaming) . viewProviders) seen) nextSeen)
    earlierLifecycle renaming (UnloadingControls accum seen outcome) (RenamedUnloading nextAccum nextSeen nextOutcome) =
      RenamedUnloading
        (\input => localStateRuntimeTransitive (accum input) (nextAccum input))
        (trans (cong (map (renameForward renaming) . viewProviders) seen) nextSeen)
        (trans outcome nextOutcome)

    0 laterLifecycle : {deps : List key} -> {provision : CoeffectSpec key} ->
      {a, b, c : Lifecycle key value world error name deps provision} ->
      (renaming : NameBijection name) -> LifecycleRelatedBy renaming a b ->
      LifecycleControlRelated b c -> LifecycleRelatedBy renaming a c
    laterLifecycle _ (RenamedInactive x) (InactiveControls y) = RenamedInactive (trans x y)
    laterLifecycle _ (RenamedReloading remaining accum seen) (ReloadingControls nextRemaining nextAccum nextSeen) =
      RenamedReloading (trans remaining nextRemaining)
        (\input => localStateRuntimeTransitive (accum input) (nextAccum input))
        (trans seen (cong viewProviders nextSeen))
    laterLifecycle _ (RenamedActive accum seen) (ActiveControls nextAccum nextSeen) =
      RenamedActive {error = error}
        (\input => localStateRuntimeTransitive (accum input) (nextAccum input))
        (trans seen (cong viewProviders nextSeen))
    laterLifecycle _ (RenamedUnloading accum seen outcome) (UnloadingControls nextAccum nextSeen nextOutcome) =
      RenamedUnloading
        (\input => localStateRuntimeTransitive (accum input) (nextAccum input))
        (trans seen (cong viewProviders nextSeen)) (trans outcome nextOutcome)

    0 beforeBridge : {a, b, c : Maybe (Fiber name key value world error)} ->
      (renaming : NameBijection name) -> FiberControlMaybeRelated a b ->
      MaybeFiberRelatedBy renaming b c -> MaybeFiberRelatedBy renaming a c
    beforeBridge _ NoControlFibers RenamedAbsent = RenamedAbsent
    beforeBridge renaming
      (SomeControlFibers (FibersControlRelated parent1 _ retired1 _ table1 _ phase1 _ parentEq retiredEq phaseEq))
      (RenamedPresent (RenamedFibers _ parent3 _ retired3 _ table3 _ phase3 mapped mappedRetired mappedPhase)) =
        RenamedPresent (RenamedFibers parent1 parent3 retired1 retired3 table1 table3 phase1 phase3
          (earlierParent renaming parentEq mapped) (trans retiredEq mappedRetired)
          (earlierLifecycle renaming phaseEq mappedPhase))

    0 afterBridge : {a, b, c : Maybe (Fiber name key value world error)} ->
      (renaming : NameBijection name) -> MaybeFiberRelatedBy renaming a b ->
      FiberControlMaybeRelated b c -> MaybeFiberRelatedBy renaming a c
    afterBridge _ RenamedAbsent NoControlFibers = RenamedAbsent
    afterBridge renaming
      (RenamedPresent (RenamedFibers parent1 _ retired1 _ table1 _ phase1 _ mapped mappedRetired mappedPhase))
      (SomeControlFibers (FibersControlRelated _ parent3 _ retired3 _ table3 _ phase3 parentEq retiredEq phaseEq)) =
        RenamedPresent (RenamedFibers parent1 parent3 retired1 retired3 table1 table3 phase1 phase3
          (laterParent renaming mapped parentEq) (trans mappedRetired retiredEq)
          (laterLifecycle renaming mappedPhase phaseEq))

||| Physical world projection across the two canonical endpoints, actual
||| replay and fixed bridge. No withdrawal membership test is needed.
export
0 l3r1OuterAmbient :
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
  worldState leftFinal = worldState rightFinal
l3r1OuterAmbient {leftCapital} {rightCapital} replay bridge =
  trans (ambientExact (endpointEffectsEquivalent (canonicalEndpoint (canonicalSchedule leftCapital))))
    (trans (ambientExact (replayedEffects replay))
      (trans (replayBridgeAmbient bridge)
        (sym (ambientExact (endpointEffectsEquivalent (canonicalEndpoint (canonicalSchedule rightCapital)))))))
