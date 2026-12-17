module DGamma.L2R25StablePlacement

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R7PlacedCoverage
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23SelectedPhase
import DGamma.L2R23ChainWord
import DGamma.L2R23GroupRanks
import DGamma.L2R24CompactPlacement
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableMotion
import DGamma.L2R25StableCompact
import DGamma.L2R25StablePhase
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The compact suffix is genuinely internal. A zero birth index alone
||| is not a guard oracle: the remaining indexed constructor is Retire.
export
0 noLifecycleInStableDelays : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary, first, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {trace : Transitions first last} -> StableSchedule ne ke owner eligible base 0 trace -> NoLifecycleBy owner trace
noLifecycleInStableDelays (StableEnd state) = NoLifecycleByEnd
noLifecycleInStableDelays (StableWait {rest} edge later) = NoLifecycleByStep (delayEdge edge) rest
  (\isLife => absurd (the (False = True) isLife)) (noLifecycleInStableDelays later)

export
0 noCatalogInStableDelays : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary, first, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {trace : Transitions first last} -> (run : StableSchedule ne ke owner eligible base 0 trace) ->
  (offset : Nat) -> scanRootCatalog offset (observedGroupTrail (observeStableSchedule run)) = []
noCatalogInStableDelays {name} {key} {world} {error} {value} {ne} {ke} {owner} {eligible} {initial} {boundary} {history} {base} {trace} run offset =
  trans (catalogFromNativeLabels offset (observedGroupTrail (observeStableSchedule run)))
    (trans (cong (labelCatalog offset) (trailChainWord (observedGroupTrail (observeStableSchedule run)))) (none run offset))
  where
    0 none : {start, end : SystemState name key value world error} -> {tail : Transitions start end} ->
      StableSchedule ne ke owner eligible base 0 tail -> (slot : Nat) -> labelCatalog slot (chainWord tail) = []
    none (StableEnd state) slot = Refl
    none (StableWait edge later) slot = none later (S slot)

||| Birth-only slice of this exact compact native output. The coverage field
||| compares catalogs of its literal full tail and literal sliced births.
||| No independently computed reference bundle enters the telescope.
public export
record CompactBirthSlice (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name) (eligible : name -> Type)
  {initial, boundary, coreStart, coreEnd, first, last : SystemState name key value world error}
  {history : Transitions initial boundary}
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history)
  (core : Transitions coreStart coreEnd) (already : List name) (n : Nat)
  {trace : Transitions first last} (source : StableSchedule ne ke owner eligible base n trace) where
  constructor MkCompactBirthSlice
  sliceCut : SystemState name key value world error
  sliceBirths : Transitions first sliceCut
  sliceAfter : Transitions sliceCut last
  0 sliceSplit : appendTransitions sliceBirths sliceAfter = trace
  0 sliceOrdered : DGamma.L2R3Attached.OrderedForcedRootBundle ne owner core already sliceBirths
  0 sliceInstalled : InstalledTrace name key world error value ne ke owner sliceBirths
  0 sliceSilent : NoLifecycleBy owner sliceAfter
  sliceTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value sliceBirths
  0 sliceWidth : transitionCount sliceBirths = n
  0 sliceCatalog : (offset : Nat) -> scanRootCatalog offset (observedGroupTrail (observeStableSchedule source)) = scanRootCatalog offset sliceTrail

||| Two native reifiers of a chain read the same catalog; the proof is
||| through actual action labels, never equality of availability proofs.
export
0 catalogOnStableChain : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (start : Nat) -> (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  scanRootCatalog start trail = labelCatalog start (chainWord trace)
catalogOnStableChain start trail = trans (catalogFromNativeLabels start trail) (cong (labelCatalog start) (trailChainWord trail))

||| Take exactly the contiguous birth prefix. Every later attachment uses
||| the immediately preceding ACTUAL birth; the final tail is left intact.
export
0 sliceCompactBirths : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner, prior : name} -> {eligible : name -> Type} -> {older : List name} ->
  {initial, boundary, coreStart, coreEnd, first, last : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  (core : Transitions coreStart coreEnd) -> {n : Nat} -> {trace : Transitions first last} ->
  {source : StableSchedule ne ke owner eligible base n trace} ->
  (0 active : installedAt @{ne} owner first = True) -> CompactStable source ->
  CompactBirthSlice name key world error value ne ke owner eligible base core (prior :: older) n source
sliceCompactBirths {first} {trace} core active (CompactDelayTail tail) =
  MkCompactBirthSlice first NoTransitions trace Refl DGamma.L2R3Attached.ForcedBundleEnd (InstalledEnd active)
    (noLifecycleInStableDelays tail) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd first) Refl (noCatalogInStableDelays tail)
sliceCompactBirths {name} {key} {world} {error} {value} {ne} {ke} {owner} {prior} {older} {base} {first} {last}
  core active (CompactKeepBirth {eligible} {n} {mid} {rest} root comp checked noRelease foreign separate tail compact) =
  build (sliceCompactBirths {prior = root} {older = prior :: older} core stillInstalled compact)
  where
    0 stillInstalled : installedAt @{ne} owner mid = True
    stillInstalled = installedAfterNonLife ne ke owner (OInsert root Root comp) OInsertTag first mid Refl checked active
    0 birth : Transition first mid
    birth = Fired ne ke (OInsert root Root comp) OInsertTag checked
    0 source : StableSchedule ne ke owner eligible base (S n) (MoreTransitions birth rest)
    source = StableBirth {first} {mid} root comp checked noRelease foreign separate tail
    0 build : CompactBirthSlice name key world error value ne ke owner eligible base core (root :: prior :: older) n tail ->
      CompactBirthSlice name key world error value ne ke owner eligible base core (prior :: older) (S n) source
    build (MkCompactBirthSlice cut births afterRun split order installed silent trail width covers) =
      MkCompactBirthSlice cut (MoreTransitions birth births) afterRun (cong (MoreTransitions birth) split)
        (DGamma.L2R3Attached.ForcedBundleStep root comp birth births Refl (DGamma.L2R3Attached.EarlierForcedRoot {earlier = prior} Here) order)
        (InstalledStep (OInsert root Root comp) OInsertTag checked births active installed) silent
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep first birth births trail) (cong S width)
        (\offset => trans (catalogOnStableChain offset (observedGroupTrail (observeStableSchedule source)))
          (cong (MkRootCatalogEntry offset root comp ::)
            (trans (sym (catalogOnStableChain (S offset) (observedGroupTrail (observeStableSchedule tail)))) (covers (S offset)))))

||| Place the actual compact result at its release. The released seed is
||| justified by the original real local episode, then the constructed
||| slice supplies the entire physical catalog of ordered later births.
export
0 placedStableOnCompact : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor, seed : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {seedComp : Component key value world error} ->
  {initial, boundary, first, last : SystemState name key value world error} -> {rest : Transitions first last} ->
  (episode : ReleaseEpisode name key world error value ne ke actor seedComp initial boundary) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (episodePrefixTrace episode)) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke actor seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (run : StableSchedule ne ke actor eligible base n rest) -> CompactStable run ->
  (0 active : supportedActiveAt @{ne} actor last = True) ->
  PlacedBundle name key world error value ne ke (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck run)
    (transitionCount (episodePrefixTrace episode))
placedStableOnCompact {name} {key} {world} {error} {value} {ne} {ke} {actor} {seed} {eligible} {n} {seedComp}
  {initial} {boundary} {first} {last} {rest} episode base ready seedCheck run shape active =
  finish (sliceCompactBirths {prior = seed} {older = []} (releaseCore episode) afterSeed shape)
  where
    0 c : Nat
    c = transitionCount (episodePrefixTrace episode)
    0 seedEdge : Transition boundary first
    seedEdge = Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck
    0 atRelease : installedAt @{ne} actor boundary = True
    atRelease = installedAtTraceEnd (episodeInstalledCore episode)
    0 afterSeed : installedAt @{ne} actor first = True
    afterSeed = installedAfterNonLife ne ke actor (OInsert seed Root seedComp) OInsertTag boundary first Refl seedCheck atRelease
    0 actual : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions (episodePrefixTrace episode) (MoreTransitions seedEdge rest))
    actual = wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck run
    0 each : (item : RootCatalogEntry name key world error value) -> (0 appears : Elem item (scanRootCatalog 0 actual)) ->
      anchorOf ne ke actual (catalogOrdinal item) = Just c
    each item appears = trans (nativeGroupCommonAnchor {ne} {ke} {seed} {owner = actor} {seedComp} base ready seedCheck
      (observeStableSchedule run) item appears) (cong Just (sym (releaseCompletesPrefix ready)))
    0 finish : CompactBirthSlice name key world error value ne ke actor eligible base (releaseCore episode) [seed] n run ->
      PlacedBundle name key world error value ne ke actual c
    finish slice = MkPlacedBundle (OInsert seed Root seedComp) c member memberTrail starts
      (trans (cong (\offset => scanRootCatalog offset memberTrail) starts)
        (sym (trans (placedCatalogAllAt ne ke c actual each) exact)))
      where
        0 bundle : Transitions boundary (sliceCut slice)
        bundle = MoreTransitions seedEdge (sliceBirths slice)
        0 order : DGamma.L2R3Attached.OrderedForcedRootBundle ne actor (releaseCore episode) [] bundle
        order = DGamma.L2R3Attached.ForcedBundleStep seed seedComp seedEdge (sliceBirths slice) Refl
          (DGamma.L2R3Attached.KeyReleased (episodeLocalRelease episode)) (sliceOrdered slice)
        0 installed : InstalledTrace name key world error value ne ke actor bundle
        installed = InstalledStep (OInsert seed Root seedComp) OInsertTag seedCheck (sliceBirths slice) atRelease (sliceInstalled slice)
        0 split : appendTransitions (episodePrefixTrace episode) (appendTransitions bundle (sliceAfter slice)) =
          appendTransitions (episodePrefixTrace episode) (MoreTransitions seedEdge rest)
        split = cong (\tail => appendTransitions (episodePrefixTrace episode) (MoreTransitions seedEdge tail)) (sliceSplit slice)
        0 located : DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value ne ke
          (appendTransitions (episodePrefixTrace episode) (appendTransitions bundle (sliceAfter slice))) (OInsert seed Root seedComp) c
        located = DGamma.L2R3AttachedGap.MkAttachedBundleOccurrence actor
          (attachBirthBody episode bundle (sliceAfter slice) order installed (sliceSilent slice) active)
          boundary (releaseCore episode) (episodeOwnedCore episode) bundle order Refl
          (MkLocatedActionOccurrence boundary first NoTransitions seedEdge (sliceBirths slice) Refl Refl)
          c (episodePhysicalCut episode) (sym (plusZeroRightNeutral c)) reflexive (gapHeadPositive c (transitionCount (sliceBirths slice)))
        0 member : DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value ne ke
          (appendTransitions (episodePrefixTrace episode) (MoreTransitions seedEdge rest)) (OInsert seed Root seedComp) c
        member = replace {p = \trace => DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value ne ke trace (OInsert seed Root seedComp) c} split located
        0 retarget : {matched : Transitions initial last} -> (0 same : appendTransitions (episodePrefixTrace episode) (appendTransitions bundle (sliceAfter slice)) = matched) ->
          (DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
            (memberBundle (replace {p = \trace => DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value ne ke trace (OInsert seed Root seedComp) c} same located)),
           bundleOffset (replace {p = \trace => DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value ne ke trace (OInsert seed Root seedComp) c} same located) = c)
        retarget Refl = (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep boundary seedEdge (sliceBirths slice) (sliceTrail slice), Refl)
        0 memberTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (memberBundle member)
        memberTrail = fst (retarget split)
        0 starts : bundleOffset member = c
        starts = snd (retarget split)
        0 exact : scanRootCatalog 0 actual = scanRootCatalog c memberTrail
        exact = catalogueTransport split
          (trans (fst (orderedWholeScans base ready seedCheck (observeStableSchedule run) seedComp c))
            (trans (cong (\cut => MkRootCatalogEntry cut seed seedComp :: scanRootCatalog (S cut) (observedGroupTrail (observeStableSchedule run)))
              (plusZeroRightNeutral c)) (cong (MkRootCatalogEntry c seed seedComp ::) (sliceCatalog slice (S c)))))
          where
            0 catalogueTransport : {matched : Transitions initial last} ->
              (0 same : appendTransitions (episodePrefixTrace episode) (appendTransitions bundle (sliceAfter slice)) = matched) ->
              scanRootCatalog 0 actual = (MkRootCatalogEntry c seed seedComp :: scanRootCatalog (S c) (sliceTrail slice)) ->
              scanRootCatalog 0 actual = scanRootCatalog c (fst (retarget same))
            catalogueTransport Refl catalog = catalog
