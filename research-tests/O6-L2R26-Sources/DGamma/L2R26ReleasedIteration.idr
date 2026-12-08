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
import DGamma.L2R25OrderedAdapter
import DGamma.L2R23ChainWord
import Data.List.Quantifiers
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

||| Place the already produced owned compact cursor. The only endpoint
||| premise is ORIGINAL activity; it is transported by native extensionality.
export
0 placeOwnedCompaction : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor, seed : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {seedComp : Component key value world error} ->
  {initial, boundary, first, oldEnd : SystemState name key value world error} -> {old : Transitions first oldEnd} ->
  (episode : ReleaseEpisode name key world error value ne ke actor seedComp initial boundary) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (episodePrefixTrace episode)) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke actor seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  {source : StableSchedule ne ke actor eligible base n old} ->
  (produced : OwnedCompaction name key world error value ne ke actor eligible base n source) ->
  (0 originalActive : supportedActiveAt @{ne} actor oldEnd = True) ->
  PlacedStableIteration name key world error value ne ke (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck source)
    (transitionCount (episodePrefixTrace episode))
placeOwnedCompaction {name} {key} {world} {error} {value} {ne} {ke} {actor} {seed} {eligible} {n} {seedComp} {oldEnd} {old}
  episode base ready seedCheck {source} produced originalActive = case framedPathAgreement path of
    (external, endpoint) => certify external endpoint
  where
    0 result : StableCompaction name key world error value ne ke actor eligible base n source
    result = MkStableCompaction (ownedEnd produced) (ownedTrace produced) (ownedSchedule produced) (ownedShape produced)
      (forgetOwnership (ownedPath produced))
    0 path : RetirePhasePath ne ke (stableMotionLength (compactMotion result))
      (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck source)
      (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck (compactSchedule result))
    path = stableOnReleaseFrame {ne} {ke} {owner = actor} {seed} {seedComp} base ready seedCheck (compactMotion result)
    0 certify : (0 external : SameExternalOrchestration ne
        (appendTransitions (episodePrefixTrace episode) (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) old))
        (appendTransitions (episodePrefixTrace episode) (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) (compactTrace result)))) ->
      (0 endpoint : RegistryExtensional name key world error value ne oldEnd (compactEnd result)) ->
      PlacedStableIteration name key world error value ne ke (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck source)
        (transitionCount (episodePrefixTrace episode))
    certify external endpoint = certifyPlaced (placedStableOnCompact {ne} {ke} {actor} {seed} {seedComp} episode base ready seedCheck
      (compactSchedule result) (compactShape result) (trans (sym (activeByExtensional ne actor endpoint)) originalActive))
      where
        0 certifyPlaced : (placement : PlacedBundle name key world error value ne ke
          (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck (compactSchedule result)) (transitionCount (episodePrefixTrace episode))) ->
          PlacedStableIteration name key world error value ne ke (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck source)
            (transitionCount (episodePrefixTrace episode))
        certifyPlaced placement = MkPlacedStableIteration
          (phaseFromOwnedCompaction {ne} {ke} {owner = actor} {seed} {seedComp} base ready seedCheck produced)
          (stableMotionLength (compactMotion result)) path external placement
          (releasedProductionCoverage {ne} {ke} {actor} {seed} {seedComp} episode base ready seedCheck
            (MkReleasedGroupCompaction result path external endpoint placement (productionBundleMember (placedMember placement))))

||| Restricted, oracle-free legacy normalization for arbitrary finite
||| stable same-release groups, followed by placement at that actual cut.
export
0 normalizeReleasedStable : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor, seed : name) -> {eligible : name -> Type} ->
  (seedComp : Component key value world error) ->
  {initial, boundary, first, oldEnd : SystemState name key value world error} -> {old : Transitions first oldEnd} ->
  (episode : ReleaseEpisode name key world error value ne ke actor seedComp initial boundary) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (episodePrefixTrace episode)) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke actor seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (n : Nat) -> (source : StableSchedule ne ke actor eligible base n old) ->
  (0 originalActive : supportedActiveAt @{ne} actor oldEnd = True) ->
  PlacedStableIteration name key world error value ne ke (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck source)
    (transitionCount (episodePrefixTrace episode))
normalizeReleasedStable ne ke actor seed seedComp episode base ready seedCheck n source originalActive =
  placeOwnedCompaction {ne} {ke} {actor} {seed} {seedComp} episode base ready seedCheck (compactOwned ne ke n source) originalActive

||| Checked conditional twin on the OLD arbitrary OrderedGroupTail input,
||| with source-only eligibility. The returned native cursor is the exact
||| old source index; the returned compact result is generated from it.
export
0 normalizeOrderedReleasedStable : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor, seed : name) -> {eligible : name -> Type} ->
  (seedComp : Component key value world error) ->
  {initial, boundary, first, oldEnd : SystemState name key value world error} -> {old : Transitions first oldEnd} ->
  (episode : ReleaseEpisode name key world error value ne ke actor seedComp initial boundary) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (episodePrefixTrace episode)) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke actor seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  OrderedGroupTail ne ke actor base old -> (0 classes : All (StableAlphabet actor eligible) (chainWord old)) ->
  (0 active : supportedActiveAt @{ne} actor oldEnd = True) ->
  (n : Nat ** (source : StableSchedule ne ke actor eligible base n old **
    PlacedStableIteration name key world error value ne ke (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck source)
      (transitionCount (episodePrefixTrace episode))))
normalizeOrderedReleasedStable ne ke actor seed seedComp episode base ready seedCheck ordered classes active =
  case stableFromOrderedGroup ordered classes of
    (n ** source) => (n ** (source ** normalizeReleasedStable ne ke actor seed seedComp episode base ready seedCheck n source active))
