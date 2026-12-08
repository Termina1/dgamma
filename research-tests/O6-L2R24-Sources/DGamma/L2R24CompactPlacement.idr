module DGamma.L2R24CompactPlacement

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import DGamma.L2R5RootCatalog
import DGamma.L2R5Extensional
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R7PlacedCoverage
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSpine
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23GroupRanks
import DGamma.L2R23MeasuredReach
import DGamma.L2R23TwoDelay
import DGamma.L2R23TwoDelayMeasure
import DGamma.L2R23TwoDelayPhases
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Once every scanned entry is assigned the same cut, placedRootsAt
||| keeps the complete chronological catalog. No membership oracle.
export
0 placedCatalogAllAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (cut : Nat) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (0 each : (item : RootCatalogEntry name key world error value) -> (0 appears : Elem item (scanRootCatalog 0 trail)) ->
    anchorOf ne ke trail (catalogOrdinal item) = Just cut) ->
  placedRootsAt ne ke trail cut = scanRootCatalog 0 trail
placedCatalogAllAt ne ke cut trail each = keepAll (scanRootCatalog 0 trail) each
  where
    0 cutReflexive : (n : Nat) -> (n == n) = True
    cutReflexive Z = Refl
    cutReflexive (S n) = cutReflexive n
    0 keepAll : (items : List (RootCatalogEntry name key world error value)) ->
      (0 atCut : (item : RootCatalogEntry name key world error value) -> (0 appears : Elem item items) ->
        anchorOf ne ke trail (catalogOrdinal item) = Just cut) ->
      filter (\entry => anchorOf ne ke trail (catalogOrdinal entry) == Just cut) items = items
    keepAll [] atCut = Refl
    keepAll (item :: rest) atCut = rewrite atCut item Here in rewrite cutReflexive cut in
      cong (item ::) (keepAll rest (\next, appears => atCut next (There appears)))

||| The actual compact interval, its birth-only attached member and every
||| member of its native catalog. No independently evaluated compact run.
public export
record CompactBirthBody (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (actor, seed, second, third : name)
  (seedComp, secondComp, thirdComp : Component key value world error)
  {initial, last : SystemState name key value world error}
  (trace : Transitions initial last) (cut : Nat) where
  constructor MkCompactBirthBody
  compactMember : DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value ne ke trace (OInsert seed Root seedComp) cut
  compactBirthTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (memberBundle compactMember)
  0 compactBundleStarts : bundleOffset compactMember = cut
  0 compactBundleCatalog : scanRootCatalog (bundleOffset compactMember) compactBirthTrail =
    [MkRootCatalogEntry cut seed seedComp, MkRootCatalogEntry (S cut) second secondComp, MkRootCatalogEntry (S (S cut)) third thirdComp]

||| The original release episode, followed by three real checked births
||| and the actual trailing native controls, directly constructs both the
||| attached grammar and its complete bundle catalog. The first is
||| KeyReleased; each later member uses the prior one in THIS bundle.
export
0 compactFromActualBirths : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor, seed, second, third : name} ->
  {seedComp, secondComp, thirdComp : Component key value world error} -> {r : Nat} ->
  {initial, boundary, first, after2, after3, last : SystemState name key value world error} ->
  {tail : Transitions after3 last} ->
  (episode : ReleaseEpisode name key world error value ne ke actor seedComp initial boundary) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (0 secondCheck : checkedApplyAction @{ne} @{ke} (OInsert second Root secondComp) first = Just (OInsertTag, after2)) ->
  (0 thirdCheck : checkedApplyAction @{ne} @{ke} (OInsert third Root thirdComp) after2 = Just (OInsertTag, after3)) ->
  (retirements : RetireSpine ne ke third actor r tail) ->
  (0 active : supportedActiveAt @{ne} actor last = True) ->
  CompactBirthBody name key world error value ne ke actor seed second third seedComp secondComp thirdComp
    (appendTransitions (episodePrefixTrace episode) (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck)
      (MoreTransitions (Fired ne ke (OInsert second Root secondComp) OInsertTag secondCheck)
        (MoreTransitions (Fired ne ke (OInsert third Root thirdComp) OInsertTag thirdCheck) tail))))
    (transitionCount (episodePrefixTrace episode))
compactFromActualBirths {name} {key} {world} {error} {value} {ne} {ke} {actor} {seed} {second} {third}
  {seedComp} {secondComp} {thirdComp} {initial} {boundary} {first} {after2} {after3} {last} {tail}
  episode seedCheck secondCheck thirdCheck retirements active =
  MkCompactBirthBody member birthsTrail Refl Refl
  where
    0 c : Nat
    c = transitionCount (episodePrefixTrace episode)
    0 birth1 : Transition boundary first
    birth1 = Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck
    0 birth2 : Transition first after2
    birth2 = Fired ne ke (OInsert second Root secondComp) OInsertTag secondCheck
    0 birth3 : Transition after2 after3
    birth3 = Fired ne ke (OInsert third Root thirdComp) OInsertTag thirdCheck
    0 births : Transitions boundary after3
    births = MoreTransitions birth1 (MoreTransitions birth2 (MoreTransitions birth3 NoTransitions))
    0 ordered : DGamma.L2R3Attached.OrderedForcedRootBundle ne actor (releaseCore episode) [] births
    ordered = DGamma.L2R3Attached.ForcedBundleStep seed seedComp birth1 _ Refl
      (DGamma.L2R3Attached.KeyReleased (episodeLocalRelease episode))
      (DGamma.L2R3Attached.ForcedBundleStep second secondComp birth2 _ Refl
        (DGamma.L2R3Attached.EarlierForcedRoot {earlier = seed} Here)
        (DGamma.L2R3Attached.ForcedBundleStep third thirdComp birth3 NoTransitions Refl
          (DGamma.L2R3Attached.EarlierForcedRoot {earlier = second} Here) DGamma.L2R3Attached.ForcedBundleEnd))
    0 atRelease : installedAt @{ne} actor boundary = True
    atRelease = installedAtTraceEnd (episodeInstalledCore episode)
    0 pastSeed : installedAt @{ne} actor first = True
    pastSeed = installedAfterNonLife ne ke actor (OInsert seed Root seedComp) OInsertTag boundary first Refl seedCheck atRelease
    0 pastSecond : installedAt @{ne} actor after2 = True
    pastSecond = installedAfterNonLife ne ke actor (OInsert second Root secondComp) OInsertTag first after2 Refl secondCheck pastSeed
    0 pastThird : installedAt @{ne} actor after3 = True
    pastThird = installedAfterNonLife ne ke actor (OInsert third Root thirdComp) OInsertTag after2 after3 Refl thirdCheck pastSecond
    0 installedBirths : InstalledTrace name key world error value ne ke actor births
    installedBirths = InstalledStep (OInsert seed Root seedComp) OInsertTag seedCheck
      (MoreTransitions birth2 (MoreTransitions birth3 NoTransitions)) atRelease
      (InstalledStep (OInsert second Root secondComp) OInsertTag secondCheck (MoreTransitions birth3 NoTransitions) pastSeed
        (InstalledStep (OInsert third Root thirdComp) OInsertTag thirdCheck NoTransitions pastSecond (InstalledEnd pastThird)))
    0 member : DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value ne ke
      (appendTransitions (episodePrefixTrace episode) (appendTransitions births tail)) (OInsert seed Root seedComp) c
    member = DGamma.L2R3AttachedGap.MkAttachedBundleOccurrence actor
      (attachBirthBody episode births tail ordered installedBirths (retireTailNoLife actor retirements) active)
      boundary (releaseCore episode) (episodeOwnedCore episode) births ordered Refl
      (MkLocatedActionOccurrence boundary first NoTransitions birth1 (MoreTransitions birth2 (MoreTransitions birth3 NoTransitions)) Refl Refl)
      c (episodePhysicalCut episode) (sym (plusZeroRightNeutral c)) reflexive (gapHeadPositive c 2)
    0 birthsTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (memberBundle member)
    birthsTrail = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep boundary birth1 (MoreTransitions birth2 (MoreTransitions birth3 NoTransitions))
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep first birth2 (MoreTransitions birth3 NoTransitions)
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep after2 birth3 NoTransitions (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd after3)))

||| Zero native gap indices eliminate as RetireEmpty at the actual cuts.
||| This is normalization of the reached cursor's grammar, not comparison
||| to the closed R22 compact reference or inference from a zero metric.
export
0 compactBodyOnCursor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor, seed, second, third : name} ->
  {seedComp, secondComp, thirdComp : Component key value world error} -> {r : Nat} ->
  {initial, boundary, first : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke actor seedComp initial boundary) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (run : TwoBirthRun name key world error value ne ke second third actor secondComp thirdComp 0 0 r first) ->
  (0 active : supportedActiveAt @{ne} actor (runEnd run) = True) ->
  CompactBirthBody name key world error value ne ke actor seed second third seedComp secondComp thirdComp
    (appendTransitions (episodePrefixTrace episode) (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck)
      (twoRunTrace run))) (transitionCount (episodePrefixTrace episode))
compactBodyOnCursor {ne} {ke} {actor} {seed} {second} {third} {seedComp} {secondComp} {thirdComp}
  episode seedCheck (MkTwoBirthRun _ _ _ a3 ending _ (RetireEmpty start) check2 _ (RetireEmpty thenState) check3 tail retired) active =
  compactFromActualBirths {ne} {ke} {actor} {seed} {second} {third} {seedComp} {secondComp} {thirdComp}
    episode seedCheck check2 check3 retired active

||| Placement on this exact actual compact cursor. The entire catalog is
||| generated from the same structural cursor, and its common release comes
||| from the common history; not a single target member is an input.
export
0 compactPlacedOnCursor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor, seed, second, third : name} ->
  {seedComp, secondComp, thirdComp : Component key value world error} -> {r : Nat} ->
  {initial, boundary, first : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke actor seedComp initial boundary) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (episodePrefixTrace episode)) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke actor seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (0 skipSecond : (b : Nat) -> scanReleaseOrdinals ne ke secondComp 0 b base = []) ->
  (0 skipThird : (b : Nat) -> scanReleaseOrdinals ne ke thirdComp 0 b base = []) ->
  (run : TwoBirthRun name key world error value ne ke second third actor secondComp thirdComp 0 0 r first) ->
  (0 active : supportedActiveAt @{ne} actor (runEnd run) = True) ->
  PlacedBundle name key world error value ne ke
    (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck
      (twoRunObservation base skipSecond skipThird run)) (transitionCount (episodePrefixTrace episode))
compactPlacedOnCursor {name} {key} {world} {error} {value} {ne} {ke} {actor} {seed} {second} {third}
  {seedComp} {secondComp} {thirdComp} {boundary} {first} episode base ready seedCheck skipSecond skipThird run active =
  case compactBodyOnCursor {ne} {ke} {actor} {seed} {second} {third} {seedComp} {secondComp} {thirdComp} episode seedCheck run active of
    MkCompactBirthBody member births starts allBirths =>
      MkPlacedBundle (OInsert seed Root seedComp) cut member births starts
        (trans allBirths (sym (trans (placedCatalogAllAt ne ke cut actual each) catalog)))
  where
    0 cut : Nat
    cut = transitionCount (episodePrefixTrace episode)
    0 actual : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions (episodePrefixTrace episode) (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck)
        (twoRunTrace run)))
    actual = orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck
      (twoRunObservation base skipSecond skipThird run)
    0 each : (item : RootCatalogEntry name key world error value) -> (0 appears : Elem item (scanRootCatalog 0 actual)) ->
      anchorOf ne ke actual (catalogOrdinal item) = Just cut
    each item appears = trans (nativeGroupCommonAnchor {ne} {ke} {seed} {owner = actor} {seedComp} base ready seedCheck
        (twoRunObservation base skipSecond skipThird run) item appears) (cong Just (sym (releaseCompletesPrefix ready)))
    0 catalog : scanRootCatalog 0 actual =
      [MkRootCatalogEntry cut seed seedComp, MkRootCatalogEntry (S cut) second secondComp, MkRootCatalogEntry (S (S cut)) third thirdComp]
    catalog = trans (twoDelayCatalog {ne} {ke} {seed} {second} {third} {owner = actor} {seedComp} {secondComp} {thirdComp}
        base ready seedCheck skipSecond skipThird run)
      (cong (\c => [MkRootCatalogEntry c seed seedComp, MkRootCatalogEntry (S c) second secondComp, MkRootCatalogEntry (S (S c)) third thirdComp])
        (sym (releaseCompletesPrefix ready)))

||| The actually reached A26 compact cursor, with terminal activity proven
||| from the original endpoint and the real composed native evolution.
export
0 measuredReachPlaced : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor, seed, second, third : name} ->
  {seedComp, secondComp, thirdComp : Component key value world error} ->
  {initial, boundary, first : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke actor seedComp initial boundary) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (episodePrefixTrace episode)) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke actor seedComp base) ->
  {0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)} ->
  {0 skipSecond : (b : Nat) -> scanReleaseOrdinals ne ke secondComp 0 b base = []} ->
  {0 skipThird : (b : Nat) -> scanReleaseOrdinals ne ke thirdComp 0 b base = []} ->
  {source : TwoBirthRun name key world error value ne ke second third actor secondComp thirdComp 1 1 0 first} ->
  (reach : MeasuredTwoDelayReach name key world error value ne ke seed second third actor seedComp secondComp thirdComp
    base seedCheck skipSecond skipThird source) ->
  (0 originalActive : supportedActiveAt @{ne} actor (runEnd source) = True) ->
  PlacedBundle name key world error value ne ke
    (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck
      (twoRunObservation base skipSecond skipThird (nextRun (moveThirdAgain (nativeMeasuredPath reach)))))
    (transitionCount (episodePrefixTrace episode))
measuredReachPlaced {ne} {ke} {actor} {seed} {second} {third} {seedComp} {secondComp} {thirdComp}
  episode base ready {seedCheck} {skipSecond} {skipThird} reach originalActive =
  compactPlacedOnCursor {ne} {ke} {actor} {seed} {second} {third} {seedComp} {secondComp} {thirdComp}
    episode base ready seedCheck skipSecond skipThird (nextRun (moveThirdAgain (nativeMeasuredPath reach)))
    (trans (sym (activeByExtensional ne actor (snd (twoDelayTerminalAgreement (nativeMeasuredPath reach))))) originalActive)
