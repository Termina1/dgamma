module DGamma.L2R26ReleasedIteration

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R6Anchors
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R8NativeWords
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableMotion
import DGamma.L2R25StableCompact
import DGamma.L2R25StablePhase
import DGamma.L2R25StablePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6FrontNormal
import DGamma.L2R6Iteration
import DGamma.L2R6IterationObligations
import DGamma.L2R6Phase
import DGamma.L2R25StableMeasure
import DGamma.L2R25ReleasedGroup
import DGamma.L2R25ReleasedCoverage
import DGamma.L2R26OwnedMotion
import DGamma.L2R26DistanceIteration
import DGamma.L2R26StableFront
import Data.List.Elem
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The original result TYPE at the actual terminal of the owned path.
||| Proofs of front/never come from observed source owner cuts and actual
||| catalog anchors, not from assumptions about a terminal trail.
export
0 phaseFromOwnedCompaction : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner, seed : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {seedComp : Component key value world error} ->
  {initial, boundary, first, oldEnd : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {old : Transitions first oldEnd} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  {source : StableSchedule ne ke owner eligible base n old} ->
  (result : OwnedCompaction name key world error value ne ke owner eligible base n source) ->
  PhaseIterationResult name key world error value ne ke (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck source)
phaseFromOwnedCompaction {name} {key} {world} {error} {value} {ne} {ke} {owner} {seed} {seedComp} {history} base ready seedCheck {source} result =
  MkPhaseIterationResult (ownedEnd result)
    (appendTransitions history (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) (ownedTrace result)))
    finalTrail steps (trans (stableScalarExact {ne} {ke} {owner} {seed} {seedComp} base ready seedCheck (ownedSchedule result))
      (compactPotentialZero (ownedShape result))) (iterationEndpoint steps)
    (MkFrontNormal True (cong fst bits) Refl) (MkForcedRootNeverRetired True (cong snd bits) Refl)
    (\item, appears, forced => snd (arbitraryGroupPhases {nameEq = ne} {keyEq = ke} {owner} {seed} {firstComp = seedComp}
      base ready seedCheck (observeStableSchedule (ownedSchedule result)) item appears))
  where
    0 finalTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions history (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) (ownedTrace result)))
    finalTrail = wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck (ownedSchedule result)
    0 steps : DistanceIteration ne ke (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck source) finalTrail
    steps = ownedDistanceIteration {ne} {ke} {owner} {seed} {seedComp} base ready seedCheck (ownedPath result)
    0 bits : scanFrontDisposition ne ke finalTrail 0 False finalTrail = (True, True)
    bits = stableReleaseFrontBits {ne} {ke} {owner} {seed} {seedComp} base ready seedCheck (ownedSchedule result)

||| The legacy and stronger paths, placement and every production member
||| share the same reached trail, not independently constructed targets.
public export
record PlacedStableIteration (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key)
  {initial, final : SystemState name key value world error} {trace : Transitions initial final}
  (source : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) (cut : Nat) where
  constructor MkPlacedStableIteration
  stablePhaseResult : PhaseIterationResult name key world error value ne ke source
  stablePathSteps : Nat
  0 stableFullPhases : RetirePhasePath ne ke stablePathSteps source (iterationTrail stablePhaseResult)
  0 stableExternalOrder : SameExternalOrchestration ne trace (iterationTrace stablePhaseResult)
  stablePlacement : PlacedBundle name key world error value ne ke (iterationTrail stablePhaseResult) cut
  0 stableMemberCoverage : (item : RootCatalogEntry name key world error value) ->
    (0 appears : Elem item (scanRootCatalog 0 (iterationTrail stablePhaseResult))) ->
    DGamma.CP3.AttachedBundleOccurrence name key world error value ne ke (iterationTrace stablePhaseResult)
      (OInsert (catalogRoot item) Root (catalogComponent item)) (catalogOrdinal item)
