module DGamma.L2R17PhaseInterval

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R5RootCatalog
import DGamma.L2R6Phase
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R16ProductionBridge
import DGamma.L2R16AnchorPhases
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Physical cut of the native trace, at an exact number of transitions.
||| Both snapshot trails are tied to the witnessed pieces, not re-executed.
public export
record PhaseNativeCut
  (name, key, world, error : Type) (value : key -> Type)
  {first, finalState : SystemState name key value world error}
  (count : Nat) (trace : Transitions first finalState) where
  constructor MkPhaseNativeCut
  cutState : SystemState name key value world error
  cutPrefix : Transitions first cutState
  cutSuffix : Transitions cutState finalState
  cutPrefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value cutPrefix
  cutSuffixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value cutSuffix
  0 exactPrefixCount : transitionCount cutPrefix = count
  0 nativeCutSplit : appendTransitions cutPrefix cutSuffix = trace

||| Back a bounded physical cut by actual prefix and suffix transitions and
||| their source snapshots. This doesn't choose where an owned core starts.
public export
0 phaseNativeCutAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} ->
  {trace : Transitions first finalState} ->
  (count : Nat) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (0 bounded : LTE count (transitionCount trace)) ->
  PhaseNativeCut name key world error value count trace
phaseNativeCutAt Z (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) bounded =
  MkPhaseNativeCut state NoTransitions NoTransitions
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) Refl Refl
phaseNativeCutAt Z (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source step rest later) bounded =
  MkPhaseNativeCut source NoTransitions (MoreTransitions step rest)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd source)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source step rest later) Refl Refl
phaseNativeCutAt (S count) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) bounded = absurd bounded
phaseNativeCutAt (S count) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source step rest later)
  (LTESucc bounded) =
    case phaseNativeCutAt count later bounded of
      MkPhaseNativeCut cut pre post prefixTrail suffixTrail counted split =>
        MkPhaseNativeCut cut (MoreTransitions step pre) post
          (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source step pre prefixTrail)
          suffixTrail (cong S counted) (cong (MoreTransitions step) split)

||| Native contiguous core: actual lifecycle and own-child release are both
||| located internally. The release ends the core by count AND endpoint.
public export
record NativePhaseInterval
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (actor : name) (component : Component key value world error)
  {first, finalState : SystemState name key value world error}
  (global : Transitions first finalState) (position : Nat) where
  constructor MkNativePhaseInterval
  intervalStart : SystemState name key value world error
  intervalEnd : SystemState name key value world error
  intervalPrefix : Transitions first intervalStart
  intervalCore : Transitions intervalStart intervalEnd
  intervalSuffix : Transitions intervalEnd finalState
  0 intervalSplit : appendTransitions intervalPrefix (appendTransitions intervalCore intervalSuffix) = global
  0 intervalOwned : ActorLifecycleOnlyExtended nameEq actor intervalCore
  lifeAction : Action name key value world error
  intervalLife : LocatedActionOccurrence lifeAction intervalCore
  0 intervalIsLife : isLifecycleAction lifeAction = True
  0 intervalLifeActor : actionOwner lifeAction = actor
  intervalRelease : DGamma.L2R3Attached.AttachedRelease name key world error value nameEq actor intervalCore component
  0 intervalLifeStrictlyBefore : LT (locatedActionOrdinal intervalLife)
    (locatedActionOrdinal (releaseOccurrence intervalRelease))
  0 intervalReleaseLastCount : transitionCount intervalCore = S (locatedActionOrdinal (releaseOccurrence intervalRelease))
  0 intervalReleaseLastEnd : actionAfterState (releaseOccurrence intervalRelease) = intervalEnd
  0 intervalReleaseGlobalOrdinal : transitionCount intervalPrefix + locatedActionOrdinal (releaseOccurrence intervalRelease) = position

||| Conditional interval consumer: the phase already owns the contiguous
||| native core and both local occurrences. Derive the actual final-state
||| equality from the exact release count, rather than assuming it.
public export
0 phaseIntervalFromCertifiedPhase : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} ->
  {trace : Transitions first finalState} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace} ->
  {entry : RootCatalogEntry name key world error value} ->
  (phase : ForcedRootPhase name key world error value nameEq keyEq trail entry) ->
  NativePhaseInterval name key world error value nameEq (phaseActor phase)
    (catalogComponent (phaseSeed phase)) trace
    (transitionCount (phasePrefix phase) + locatedActionOrdinal (releaseOccurrence (phaseRelease phase)))
phaseIntervalFromCertifiedPhase phase = MkNativePhaseInterval
  (phaseCoreStart phase) (phaseCoreEnd phase) (phasePrefix phase) (phaseCore phase) (phaseSuffix phase)
  (phaseGlobalSplit phase) (phaseExtended phase) (phaseLifeAction phase) (phaseLife phase)
  (trans (phaseLifecycleEquation phase) (phaseLifecycleAccepted phase)) (phaseLifeOwner phase)
  (phaseRelease phase) (phaseLifeBeforeRelease phase) (phaseReleaseEndsCore phase)
  (lastStepEnd (beforeActionOccurrence (releaseOccurrence (phaseRelease phase)))
    (locatedTransition (releaseOccurrence (phaseRelease phase)))
    (afterActionOccurrence (releaseOccurrence (phaseRelease phase)))
    (trans (cong transitionCount (actionOccurrenceDecomposition (releaseOccurrence (phaseRelease phase))))
      (phaseReleaseEndsCore phase))) Refl
  where
    0 lastStepEnd : {start, before, afterState, end : SystemState name key value world error} ->
      (pre : Transitions start before) -> (step : Transition before afterState) ->
      (post : Transitions afterState end) ->
      (0 counted : transitionCount (appendTransitions pre (MoreTransitions step post)) = S (transitionCount pre)) ->
      afterState = end
    lastStepEnd NoTransitions step NoTransitions counted = Refl
    lastStepEnd NoTransitions step (MoreTransitions next later) counted = absurd (injective counted)
    lastStepEnd (MoreTransitions head rest) step post counted = lastStepEnd rest step post (injective counted)

||| TYPE ONLY: localize an authentic, history-accepted global release in a
||| contiguous native core. The cut locator alone cannot extract the core
||| start or the strictly earlier lifecycle. No inhabitant is declared.
public export
NativeOwnedIntervalFromReleaseHistoryObligation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} ->
  {trace : Transitions first finalState} ->
  (nameEq : DecEq name) -> (actor : name) -> (component : Component key value world error) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) -> Type
NativeOwnedIntervalFromReleaseHistoryObligation {name} {key} {world} {error} {value} {trace}
  nameEq actor component trail =
  (release : DGamma.L2R3Attached.AttachedRelease name key world error value nameEq actor trace component) ->
  (0 accepted : phaseReleaseCheck nameEq actor 0 (locatedActionOrdinal (releaseOccurrence release))
    False (phaseEvents nameEq trail) = True) ->
  (packet : NativePhaseInterval name key world error value nameEq actor component trace
    (locatedActionOrdinal (releaseOccurrence release)) **
    (releasedChild (intervalRelease packet) = releasedChild release,
     actionBeforeState (releaseOccurrence (intervalRelease packet)) = actionBeforeState (releaseOccurrence release),
     actionAfterState (releaseOccurrence (intervalRelease packet)) = actionAfterState (releaseOccurrence release)))

||| All four old structural phases yield concrete native intervals. Their
||| global release ordinals are 3 and 5, hence end cuts 4 and 6. The hoist
||| past Remove2 is deliberately not in this fixture family.
public export
0 anchorNativePhaseIntervals : (crossed, firstRoot : Bool) ->
  NativePhaseInterval Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
    0 (anchorComponent firstRoot) (anchorTrace crossed) (if firstRoot then 3 else 5)
anchorNativePhaseIntervals False True = phaseIntervalFromCertifiedPhase (anchorPhase False True)
anchorNativePhaseIntervals False False = phaseIntervalFromCertifiedPhase (anchorPhase False False)
anchorNativePhaseIntervals True True = phaseIntervalFromCertifiedPhase (anchorPhase True True)
anchorNativePhaseIntervals True False = phaseIntervalFromCertifiedPhase (anchorPhase True False)
