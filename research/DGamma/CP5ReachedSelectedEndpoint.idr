module DGamma.CP5ReachedSelectedEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R1InertEndpoint
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5ReachedAmbient
import DGamma.CP5ReachedEmptyRows
import DGamma.CP5ReachedSelectedAmbient
import DGamma.CP5ReachedSelectedDomain
import DGamma.CP5ReachedSelectedPrograms
import DGamma.CP5ReachedSelectedSupport
import DGamma.CP5TrivialAmbient
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| At two physically present rows, compare immutable registration data,
||| retirement, quiet lifecycle, ordered tables and the actual stored undo.
export
0 reachedSelectionPresentResult :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {ids : NativeCandidateIDs ne ke left right} -> ReachedSelectionFrame protocol ids ->
  TraceNoAmbientWrites left -> TraceNoAmbientWrites right ->
  (actor : name) -> (cellL, cellR : Fiber name key value world error) ->
  lookupFiber @{ne} actor (registry endL) = Just cellL -> lookupFiber @{ne} actor (registry endR) = Just cellR ->
  (FiberControlRelated cellL cellR,
    bindings (effectTables (projectEffectState @{ne} endL) actor) = bindings (effectTables (projectEffectState @{ne} endR) actor))
reachedSelectionPresentResult {name} {key} {world} {error} {value} {ne} {ke} {endL} {endR} {left} {right} {ids}
    frame silentL silentR actor lf rf foundL foundR =
  finish lf rf foundL foundR (reachedSelectedMetadata ids (seedFresh frame) (selectionEmpty frame) right NoTransitions
    (currentBirthTraceAppendEmpty name key world error value right) actor lf rf foundL foundR)
  where
    0 resultRows : Type
    resultRows = bindings (effectTables (projectEffectState @{ne} endL) actor) = bindings (effectTables (projectEffectState @{ne} endR) actor)

    0 activeAt : {state : SystemState name key value world error} ->
      L3R65ActiveRow ne state actor -> (cell : Fiber name key value world error) ->
      lookupFiber @{ne} actor (registry state) = Just cell -> isActive (fiberLifecycle cell) = True
    activeAt (MkL3R65ActiveRow c p b t u v read) cell found =
      cong (\fiber => isActive (fiberLifecycle fiber)) (sym (justInjective (trans (sym read) found)))

    0 finish : (cellL, cellR : Fiber name key value world error) ->
      lookupFiber @{ne} actor (registry endL) = Just cellL -> lookupFiber @{ne} actor (registry endR) = Just cellR ->
      (fiberParent cellL, fiberComponent cellL) = (fiberParent cellR, fiberComponent cellR) ->
      (FiberControlRelated cellL cellR, resultRows)
    finish (MkFiber c p bL tL lifeL) (MkFiber _ _ bR tR lifeR) atL atR Refl = compare lifeL lifeR atL atR
      where
        0 compare : (a, b : Lifecycle key value world error name (dependencies (componentDependencies c)) (componentProvisions c)) ->
          lookupFiber @{ne} actor (registry endL) = Just (MkFiber c p bL tL a) ->
          lookupFiber @{ne} actor (registry endR) = Just (MkFiber c p bR tR b) ->
          (FiberControlRelated (MkFiber c p bL tL a) (MkFiber c p bR tR b), resultRows)
        compare a@(Inactive _) b@(Inactive _) seenL seenR =
          (FibersControlRelated p p bL bR tL tR a b Refl
            (reachedSelectionRetired frame actor (MkFiber c p bL tL a) (MkFiber c p bR tR b) seenL seenR)
            (clean (l3r1WithdrawnFiberCleanInactive ne endL (seedNoFailed frame) actor (MkFiber c p bL tL a) seenL Refl)
              (l3r1WithdrawnFiberCleanInactive ne endR (candidateNoFailed frame) actor (MkFiber c p bR tR b) seenR Refl)),
           trans (reachedInactiveEntriesFromEmpty ne ke actor left (selectionEmpty frame) (wordAligned (physicalWordL ids))
              silentL (installedAtFound ne actor endL (MkFiber c p bL tL a) seenL))
             (sym (reachedInactiveEntriesFromEmpty ne ke actor right (selectionEmpty frame) (wordAligned (physicalWordR ids))
              silentR (installedAtFound ne actor endR (MkFiber c p bR tR b) seenR))))
          where
            0 clean : {l, r : Lifecycle key value world error name (dependencies (componentDependencies c)) (componentProvisions c)} ->
              l = Inactive Nothing -> r = Inactive Nothing -> LifecycleControlRelated l r
            clean Refl Refl = InactiveControls Refl
        compare (Active uL vL) (Active uR vR) seenL seenR =
          case reachedSelectionActiveResult frame silentL silentR actor c p p bL bR tL tR uL uR vL vR seenL seenR of
            (rows, undo, views) => (FibersControlRelated p p bL bR tL tR (Active uL vL) (Active uR vR) Refl
              (reachedSelectionRetired frame actor (MkFiber c p bL tL (Active uL vL)) (MkFiber c p bR tR (Active uR vR)) seenL seenR)
              (ActiveControls {error} (\probe => replace {p = LocalStateRuntimeRelated (uL probe)} (cong (\undo => undo probe) undo)
                (localStateRuntimeReflexive (uL probe)))
                views),
              trans (cong bindings (projectedActorTable ne actor endL (MkFiber c p bL tL (Active uL vL)) seenL))
                (trans (cong bindings rows) (sym (cong bindings (projectedActorTable ne actor endR (MkFiber c p bR tR (Active uR vR)) seenR)))))
        compare (Inactive outcome) (Active u v) seenL seenR = case reachedSelectionActiveForward (reverseSelectionFrame frame) actor
            (MkL3R65ActiveRow c p bR tR u v seenR) of
          (peer ** _) => void (absurd (activeAt peer (MkFiber c p bL tL (Inactive outcome)) seenL))
        compare (Active u v) (Inactive outcome) seenL seenR = case reachedSelectionActiveForward frame actor
            (MkL3R65ActiveRow c p bL tL u v seenL) of
          (peer ** _) => void (absurd (activeAt peer (MkFiber c p bR tR (Inactive outcome)) seenR))
        compare (Reloading rest u v) _ seenL _ = void (absurd (quietFiberFromState ne ke endL (seedSettled frame) actor (MkFiber c p bL tL (Reloading rest u v)) seenL))
        compare (Unloading u v e) _ seenL _ = void (absurd (quietFiberFromState ne ke endL (seedSettled frame) actor (MkFiber c p bL tL (Unloading u v e)) seenL))
        compare _ (Reloading rest u v) _ seenR = void (absurd (quietFiberFromState ne ke endR (candidateSettled frame) actor (MkFiber c p bR tR (Reloading rest u v)) seenR))
        compare _ (Unloading u v e) _ seenR = void (absurd (quietFiberFromState ne ke endR (candidateSettled frame) actor (MkFiber c p bR tR (Unloading u v e)) seenR))

||| Native exact effects and full literal controls of the checked seed and
||| candidate. Ambient silence on the candidate is derived, not required.
export
0 reachedSelectionEquivalent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {ids : NativeCandidateIDs ne ke left right} -> ReachedSelectionFrame protocol ids ->
  TraceNoAmbientWrites left -> SystemEquivalent name key world error value ne ke endL endR
reachedSelectionEquivalent {name} {key} {world} {error} {value} {ne} {ke} {endL} {endR} {left} {right} frame silent =
  MkSystemEquivalent
    (MkEffectStateRelated (trans (reachedSegmentAmbient left (\_, seen => seen) silent)
      (sym (reachedSegmentAmbient right (\_, seen => seen) silentR))) (\actor => snd (observe actor)))
    (MkControlEquivalent (\actor => fst (observe actor)))
  where
    0 silentR : TraceNoAmbientWrites right
    silentR = reachedSelectionSilence frame silent

    0 observation : name -> Type
    observation actor = (FiberControlMaybeRelated (lookupFiber {world} {error} {value} @{ne} actor (registry endL))
      (lookupFiber {world} {error} {value} @{ne} actor (registry endR)),
      bindings (effectTables (projectEffectState @{ne} endL) actor) = bindings (effectTables (projectEffectState @{ne} endR) actor))

    0 observe : (actor : name) -> observation actor
    observe actor = atSeed (lookupFiber @{ne} actor (registry endL)) Refl
      where
        0 atAbsent : lookupFiber {world} {error} {value} @{ne} actor (registry endL) = Nothing ->
          (peer : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry endR) = peer -> observation actor
        atAbsent missing Nothing also = rewrite missing in rewrite also in (NoControlFibers, Refl)
        atAbsent missing (Just peer) found = case reachedSelectionPresentForward (reverseSelectionFrame frame) actor peer found of
          (_ ** restored) => void (nothingIsNotJust (trans (sym missing) restored))

        0 atSeed : (seen : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry endL) = seen -> observation actor
        atSeed Nothing missing = atAbsent missing (lookupFiber @{ne} actor (registry endR)) Refl
        atSeed (Just cell) found = case reachedSelectionPresentForward frame actor cell found of
          (peer ** peerFound) => case reachedSelectionPresentResult frame silent silentR actor cell peer found peerFound of
            (controls, rows) => (replace {p = \l => FiberControlMaybeRelated l (lookupFiber @{ne} actor (registry endR))} (sym found)
              (replace {p = FiberControlMaybeRelated (Just cell)} (sym peerFound) (SomeControlFibers controls)), rows)
