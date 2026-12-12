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

||| Track this requested key through the exact ordered bindings on the
||| same-name effect legs and the sealed bridge's pointwise lookup step.
||| Nothing here equates whole effect-table functions or registry order.
export
0 l3r1OuterTableLookup :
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
  (wanted : key) ->
  lookupBinding {key = key} {value = value} @{keyEq} wanted
    (effectTables (projectEffectState @{nameEq} leftFinal) selected) =
  lookupBinding {key = key} {value = value} @{keyEq} wanted
    (effectTables (projectEffectState @{nameEq} rightFinal)
      (renameForward (expectedBridgeBijection sameInputs) selected))
l3r1OuterTableLookup {key} {value} {nameEq} {keyEq} {leftFinal} {rightFinal} {replayedFinal}
  {sameInputs} {leftCapital} {rightCapital} replay bridge selected wanted =
    trans
      (readOrdered (effectTables (projectEffectState @{nameEq} leftFinal) selected)
        (effectTables (projectEffectState @{nameEq} (canonicalFinal (canonicalSchedule leftCapital))) selected)
        (tablesExact (endpointEffectsEquivalent (canonicalEndpoint (canonicalSchedule leftCapital))) selected))
      (trans
        (readOrdered (effectTables (projectEffectState @{nameEq} (canonicalFinal (canonicalSchedule leftCapital))) selected)
          (effectTables (projectEffectState @{nameEq} replayedFinal) selected)
          (tablesExact (replayedEffects replay) selected))
        (trans (replayBridgeTables bridge selected wanted)
          (sym (readOrdered
            (effectTables (projectEffectState @{nameEq} rightFinal)
              (renameForward (expectedBridgeBijection sameInputs) selected))
            (effectTables (projectEffectState @{nameEq} (canonicalFinal (canonicalSchedule rightCapital)))
              (renameForward (expectedBridgeBijection sameInputs) selected))
            (tablesExact (endpointEffectsEquivalent (canonicalEndpoint (canonicalSchedule rightCapital)))
              (renameForward (expectedBridgeBijection sameInputs) selected))))))
  where
    0 readOrdered : (a, b : CoeffectContext key value) -> bindings a = bindings b ->
      lookupBinding @{keyEq} wanted a = lookupBinding @{keyEq} wanted b
    readOrdered (MkCoeffectContext sourceRows _) (MkCoeffectContext targetRows _) same =
      cong (lookupEntries @{keyEq} wanted) same

||| Rebase the sealed bridge on the reached side after a distinct nominal
||| replay. Consume the actual reached fiber at the new raw coordinate; its
||| ordered-table lookup travels through the renaming relation and the bridge.
||| The right index is E(rho^-1(new)), not E(new) and not a generation map.
export
0 l3r1ReachedTableFactor :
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
  (bridge : ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq
    left right sameInputs leftCapital replayedTrace occurrences rightCapital) ->
  {reachedFinal : SystemState name key value world error} ->
  (rho : NameBijection name) ->
  SystemEquivalentByRenaming name key world error value nameEq keyEq rho replayedFinal reachedFinal ->
  (source, reached : name) -> renameForward rho source = reached ->
  (newFiber : Fiber name key value world error) ->
  lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} reached (registry reachedFinal) = Just newFiber ->
  (wanted : key) ->
  (renameForward (composeNameBijection
    (MkNameBijection (renameBackward rho) (renameForward rho) (renameRightInverse rho) (renameLeftInverse rho))
    (expectedBridgeBijection sameInputs)) reached = renameForward (expectedBridgeBijection sameInputs) source,
   lookupBinding {key = key} {value = value} @{keyEq} wanted (ownedValues (fiberTable newFiber)) =
   lookupBinding {key = key} {value = value} @{keyEq} wanted
     (effectTables (projectEffectState @{nameEq} (canonicalFinal (canonicalSchedule rightCapital)))
       (renameForward (composeNameBijection
         (MkNameBijection (renameBackward rho) (renameForward rho) (renameRightInverse rho) (renameLeftInverse rho))
         (expectedBridgeBijection sameInputs)) reached)))
l3r1ReachedTableFactor {name} {key} {world} {error} {value} {nameEq} {keyEq}
  {sameInputs} {rightCapital} bridge {reachedFinal} rho transported source reached reachedAt newFiber found wanted =
    (rightCoordinate,
     trans (sym reachedRead)
       (trans (sym (trans (renamedTables transported source wanted)
          (cong (\spot => lookupBinding {key = key} {value = value} @{keyEq} wanted
            (effectTables (projectEffectState @{nameEq} reachedFinal) spot)) reachedAt)))
         (trans (replayBridgeTables bridge source wanted)
           (cong (\spot => lookupBinding {key = key} {value = value} @{keyEq} wanted
             (effectTables (projectEffectState @{nameEq} (canonicalFinal (canonicalSchedule rightCapital))) spot))
             (sym rightCoordinate)))))
  where
    0 rightCoordinate :
      renameForward (composeNameBijection
        (MkNameBijection (renameBackward rho) (renameForward rho) (renameRightInverse rho) (renameLeftInverse rho))
        (expectedBridgeBijection sameInputs)) reached = renameForward (expectedBridgeBijection sameInputs) source
    rightCoordinate = cong (renameForward (expectedBridgeBijection sameInputs))
      (trans (cong (renameBackward rho) (sym reachedAt)) (renameLeftInverse rho source))

    0 reachedRead : lookupBinding {key = key} {value = value} @{keyEq} wanted
      (effectTables (projectEffectState @{nameEq} reachedFinal) reached) =
      lookupBinding {key = key} {value = value} @{keyEq} wanted (ownedValues (fiberTable newFiber))
    reachedRead = rewrite found in Refl

||| Separately factor the generation map at an actual generated O-Insert.
||| Follow its witnessed operational origin back through the left canonical
||| occurrence correspondence. The sealed bridge supplies the authentic right
||| occurrence and accepted original-to-original generation equation.
||| This uses only the generated occurrence law; it says nothing about roots.
export
0 l3r1GeneratedOriginFactor :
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
  (bridge : ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq
    left right sameInputs leftCapital replayedTrace occurrences rightCapital) ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration child parent component replayedTrace) ->
  isSupported {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} @{keyEq} child leftFinal = True ->
  (rightBirth : LocatedGeneratedRegistration
    (renameForward (expectedBridgeBijection sameInputs) child)
    (renameForward (expectedBridgeBijection sameInputs) parent) component
    (canonicalTrace (canonicalSchedule rightCapital)) **
    generationForward (generatedGenerationBijection sameInputs)
      (generationBackward (replayGenerationRenaming (canonicalOccurrenceCorrespondence leftCapital))
        (generationBackward (replayGenerationRenaming occurrences) (registrationGeneration birth))) =
    registrationGeneration (replayGeneratedRegistrationOrigin (canonicalOccurrenceCorrespondence rightCapital) rightBirth))
l3r1GeneratedOriginFactor {name} {key} {world} {error} {value} {sameInputs}
  {leftCapital} {occurrences} bridge birth supported =
    case replayedGeneratedBirthMatched bridge birth supported of
      (sourceBirth ** (exactSource, (rightBirth ** matched))) =>
        (rightBirth ** trans
          (cong (generationForward (generatedGenerationBijection sameInputs))
            (trans (cong (generationBackward (replayGenerationRenaming (canonicalOccurrenceCorrespondence leftCapital)))
              (trans (undoAt occurrences birth) (sym (cong registrationGeneration exactSource))))
              (undoAt (canonicalOccurrenceCorrespondence leftCapital) sourceBirth)))
          matched)
  where
    0 undoAt : {a0, a1, b0, b1 : SystemState name key value world error} ->
      {source : Transitions a0 a1} -> {reached : Transitions b0 b1} ->
      {n, owner : name} -> {component : Component key value world error} ->
      (sites : ActionRegistrationReplayCorrespondence name key world error value source reached) ->
      (childBirth : LocatedGeneratedRegistration n owner component reached) ->
      generationBackward (replayGenerationRenaming sites) (registrationGeneration childBirth) =
      registrationGeneration (replayGeneratedRegistrationOrigin sites childBirth)
    undoAt sites childBirth = trans
      (cong (generationBackward (replayGenerationRenaming sites)) (sym (replayGeneratedOrdinalPreserved sites childBirth)))
      (generationLeftInverse (replayGenerationRenaming sites)
        (registrationGeneration (replayGeneratedRegistrationOrigin sites childBirth)))
