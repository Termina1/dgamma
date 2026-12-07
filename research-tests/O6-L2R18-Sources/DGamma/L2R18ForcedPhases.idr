module DGamma.L2R18ForcedPhases

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.L2R5RootCatalog
import DGamma.L2R6Phase
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R7CatalogBirth
import DGamma.L2R7Classifier
import DGamma.L2R7ObservedAny
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R13PhaseEntry
import DGamma.L2R14PhaseRelease
import DGamma.L2R14PhaseSeed
import DGamma.L2R15PhaseActor
import DGamma.L2R17PhaseInterval
import DGamma.L2R18ReleaseInterval
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Move from the inclusive release ordinal to its exclusive end count.
export
0 intervalExclusiveOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} -> {trace : Transitions first finalState} ->
  {nameEq : DecEq name} -> {actor : name} -> {component : Component key value world error} ->
  {position : Nat} ->
  (interval : NativePhaseInterval name key world error value nameEq actor component trace position) ->
  transitionCount (intervalPrefix interval) + S (locatedActionOrdinal (releaseOccurrence (intervalRelease interval))) = S position
intervalExclusiveOrdinal interval =
  trans (sym (plusSuccRightSucc (transitionCount (intervalPrefix interval))
    (locatedActionOrdinal (releaseOccurrence (intervalRelease interval)))))
    (cong S (intervalReleaseGlobalOrdinal interval))

||| The interval end agrees with the actual maximum. The core-length bound
||| is transported from the accepted catalog anchor, not chosen separately.
export
0 assemblePhaseAtAnchor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} -> {trace : Transitions first finalState} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (entry, seed : RootCatalogEntry name key world error value) -> (anchor : Nat) ->
  (0 seedMember : Elem seed (scanRootCatalog 0 trail)) ->
  (0 seedAccepted : phaseAnchorSeedCheck nameEq keyEq trail entry anchor seed = True) ->
  (0 found : anchorOf nameEq keyEq trail (catalogOrdinal entry) = Just anchor) ->
  (0 bounded : LTE anchor (catalogOrdinal entry)) ->
  (0 positive : S (pred anchor) = anchor) ->
  (actor : name) ->
  (interval : NativePhaseInterval name key world error value nameEq actor (catalogComponent seed) trace (pred anchor)) ->
  ForcedRootPhase name key world error value nameEq keyEq trail entry
assemblePhaseAtAnchor nameEq keyEq trail entry seed anchor seedMember seedAccepted found bounded positive actor interval =
  MkForcedRootPhase seed seedMember (fst (phaseSeedAcceptedParts nameEq keyEq trail entry seed anchor seedAccepted))
    (fst (snd (phaseSeedAcceptedParts nameEq keyEq trail entry seed anchor seedAccepted))) actor
    (intervalStart interval) (intervalEnd interval) (intervalPrefix interval) (intervalCore interval) (intervalSuffix interval)
    (intervalOwned interval) (intervalSplit interval) (intervalRelease interval) (lifeAction interval) (intervalLife interval)
    True (intervalIsLife interval) Refl (intervalLifeActor interval) (intervalLifeStrictlyBefore interval)
    (intervalReleaseLastCount interval)
    (trans found (cong Just (sym (trans (intervalExclusiveOrdinal interval) positive))))
    (replace {p = \endCount => LTE endCount (catalogOrdinal entry)}
      (sym (trans (cong (transitionCount (intervalPrefix interval) +) (intervalReleaseLastCount interval))
        (trans (intervalExclusiveOrdinal interval) positive))) bounded)

||| Transport the authentic scanner acceptance to the release's OWN ordinal
||| and the produced interval back to the exposed scan index.
export
0 intervalAtAcceptedOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} -> {trace : Transitions first finalState} ->
  (nameEq : DecEq name) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (actor : name) -> (component : Component key value world error) -> (ordinal : Nat) ->
  (release : DGamma.L2R3Attached.AttachedRelease name key world error value nameEq actor trace component) ->
  (0 actual : locatedActionOrdinal (releaseOccurrence release) = ordinal) ->
  (0 history : phaseReleaseCheck nameEq actor 0 ordinal False (phaseEvents nameEq trail) = True) ->
  NativePhaseInterval name key world error value nameEq actor component trace ordinal
intervalAtAcceptedOrdinal {name} {key} {world} {error} {value} {trace} nameEq trail actor component ordinal release actual history =
  replace {p = \index => NativePhaseInterval name key world error value nameEq actor component trace index}
    actual (fst (nativeOwnedIntervalFromReleaseHistory nameEq actor component trail release
      (replace {p = \index => phaseReleaseCheck nameEq actor 0 index False (phaseEvents nameEq trail) = True}
        (sym actual) history)))

||| From a seed hit at the observed maximum and native scan acceptance,
||| produce the phase. The hit's own release supplies—not assumes—the core.
export
0 phaseFromAcceptedSeedHit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} -> {trace : Transitions first finalState} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (entry : RootCatalogEntry name key world error value) -> (anchor : Nat) ->
  (0 member : Elem entry (scanRootCatalog 0 trail)) ->
  (0 accepted : phaseScanOk nameEq keyEq trail = True) ->
  (0 observed : anchorOf nameEq keyEq trail (catalogOrdinal entry) = Just anchor) ->
  AnyHit (phaseAnchorSeedCheck nameEq keyEq trail entry anchor) (scanRootCatalog 0 trail) ->
  ForcedRootPhase name key world error value nameEq keyEq trail entry
phaseFromAcceptedSeedHit nameEq keyEq trail entry anchor member accepted observed
  (MkAnyHit seed seedMember seedAccepted) =
  case phaseAnchorCountBound nameEq keyEq trail entry anchor observed member accepted of
    (bounded, maximumMember, positive) =>
      assemblePhaseAtAnchor nameEq keyEq trail entry seed anchor seedMember seedAccepted observed bounded positive
        (fst (fst (phaseSeedRelease nameEq keyEq trail entry seed anchor seedAccepted)))
        (intervalAtAcceptedOrdinal nameEq trail
          (fst (fst (phaseSeedRelease nameEq keyEq trail entry seed anchor seedAccepted))) (catalogComponent seed) (pred anchor)
          (snd (fst (phaseSeedRelease nameEq keyEq trail entry seed anchor seedAccepted)))
          (snd (phaseSeedRelease nameEq keyEq trail entry seed anchor seedAccepted))
          (phaseSeedNativeHistory nameEq keyEq trail entry seed anchor seedAccepted))

||| General producer on scanner-accepted native trails, using the independent
||| forcing derivation. Both the forced phase and its actual birth are outputs.
||| No converse (structural phase implies successful scan) is claimed.
export
0 produceForcedRootPhaseAndBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} -> {trace : Transitions first finalState} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (0 accepted : phaseScanOk nameEq keyEq trail = True) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (scanRootCatalog 0 trail)) ->
  (0 forced : ForcedOnTrace nameEq keyEq trail (catalogOrdinal entry)) ->
  (ForcedRootPhase name key world error value nameEq keyEq trail entry,
   CatalogBirthAt name key world error value entry 0 trace)
produceForcedRootPhaseAndBirth nameEq keyEq trail accepted entry member forced =
  case produceForcedPhaseEntry nameEq keyEq trail entry member accepted
    (classifyForcedComplete nameEq keyEq trail entry
      (any (\seed => catalogOrdinal seed <= catalogOrdinal entry &&
        keyForcedOrdinal nameEq keyEq trail (catalogOrdinal seed)) (scanRootCatalog 0 trail)) Refl forced) of
    (anchor ** (observed, hit, birth)) =>
      (phaseFromAcceptedSeedHit nameEq keyEq trail entry anchor member accepted observed hit, birth)

||| All forced catalog members of a scanner-accepted trail have phases.
||| This family can be passed directly to the existing research consumers;
||| it is not an all-phase move existence or a normalization theorem.
public export
0 produceForcedRootPhases : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} -> {trace : Transitions first finalState} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (0 accepted : phaseScanOk nameEq keyEq trail = True) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (scanRootCatalog 0 trail)) ->
  (0 forced : ForcedOnTrace nameEq keyEq trail (catalogOrdinal entry)) ->
  ForcedRootPhase name key world error value nameEq keyEq trail entry
produceForcedRootPhases nameEq keyEq trail accepted entry member forced =
  fst (produceForcedRootPhaseAndBirth nameEq keyEq trail accepted entry member forced)
