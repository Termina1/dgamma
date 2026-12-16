module DGamma.L2R21GroupTerminal

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R4OrdinalObservation
import DGamma.L2R7PlacedCoverage
import DGamma.L2R5Extensional
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R8NativeWords
import DGamma.L2R19IndexedCore
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireNormalize
import DGamma.L2R21Episode
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

import DGamma.L2R21Group

%default total
%unbound_implicits off

||| Two actual native births: the first is KeyReleased, the second is only
||| attached by EarlierForcedRoot, introduced by consuming the first edge.
export
0 pairedEpisodeMember : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor, seed, later : name} ->
  {firstComp, nextComp : Component key value world error} ->
  {initial, boundary, afterFirst, afterSecond, last : SystemState name key value world error} ->
  (source : ReleaseEpisode name key world error value nameEq keyEq actor firstComp initial boundary) ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  (0 secondCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert later Root nextComp) afterFirst = Just (OInsertTag, afterSecond)) ->
  (suffix : Transitions afterSecond last) -> (0 noLater : NoLifecycleBy actor suffix) ->
  (0 active : supportedActiveAt @{nameEq} actor last = True) ->
  DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value nameEq keyEq
    (appendTransitions (episodePrefixTrace source) (MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
      (MoreTransitions (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag secondCheck) suffix)))
    (OInsert seed Root firstComp) (transitionCount (episodePrefixTrace source))
pairedEpisodeMember {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {seed} {later} {firstComp} {nextComp}
  {boundary} {afterFirst} {afterSecond} source firstCheck secondCheck suffix noLater active =
  DGamma.L2R3AttachedGap.MkAttachedBundleOccurrence actor (attachBirthBody source bundle suffix ordered installed noLater active)
    boundary (releaseCore source) (episodeOwnedCore source) bundle ordered Refl
    (MkLocatedActionOccurrence boundary afterFirst NoTransitions firstEdge (MoreTransitions secondEdge NoTransitions) Refl Refl)
    (transitionCount (episodePrefixTrace source)) (episodePhysicalCut source)
    (sym (plusZeroRightNeutral (transitionCount (episodePrefixTrace source)))) reflexive
    (gapHeadPositive (transitionCount (episodePrefixTrace source)) 1)
  where
    0 firstEdge : Transition boundary afterFirst
    firstEdge = Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck
    0 secondEdge : Transition afterFirst afterSecond
    secondEdge = Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag secondCheck
    0 bundle : Transitions boundary afterSecond
    bundle = MoreTransitions firstEdge (MoreTransitions secondEdge NoTransitions)
    0 ordered : DGamma.L2R3Attached.OrderedForcedRootBundle nameEq actor (releaseCore source) [] bundle
    ordered = DGamma.L2R3Attached.ForcedBundleStep seed firstComp firstEdge (MoreTransitions secondEdge NoTransitions) Refl
      (DGamma.L2R3Attached.KeyReleased (episodeLocalRelease source))
      (DGamma.L2R3Attached.ForcedBundleStep later nextComp secondEdge NoTransitions Refl
        (DGamma.L2R3Attached.EarlierForcedRoot {earlier = seed} Here) DGamma.L2R3Attached.ForcedBundleEnd)
    0 installedAtRelease : installedAt @{nameEq} actor boundary = True
    installedAtRelease = installedAtTraceEnd (episodeInstalledCore source)
    0 installedAfterFirst : installedAt @{nameEq} actor afterFirst = True
    installedAfterFirst = installedAfterNonLife nameEq keyEq actor (OInsert seed Root firstComp) OInsertTag boundary afterFirst Refl firstCheck installedAtRelease
    0 installed : InstalledTrace name key world error value nameEq keyEq actor bundle
    installed = InstalledStep (OInsert seed Root firstComp) OInsertTag firstCheck (MoreTransitions secondEdge NoTransitions)
      installedAtRelease (InstalledStep (OInsert later Root nextComp) OInsertTag secondCheck NoTransitions installedAfterFirst
        (InstalledEnd (installedAfterNonLife nameEq keyEq actor (OInsert later Root nextComp) OInsertTag afterFirst afterSecond Refl secondCheck installedAfterFirst)))

||| The normalized ordered group has a genuine PlacedBundle. Both entries
||| are computed from the checked terminal trail; the second is covered by
||| its rank, not by using the first occurrence as a surrogate.
public export
0 groupTerminalPlaced : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor, seed, later : name} ->
  {firstComp, nextComp : Component key value world error} -> {n : Nat} ->
  {initial, boundary, afterFirst, oldEnd : SystemState name key value world error} -> {oldTrace : Transitions initial oldEnd} ->
  (source : ReleaseEpisode name key world error value nameEq keyEq actor firstComp initial boundary) ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (episodePrefixTrace source)} ->
  {start : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldTrace} ->
  {0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)} ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq actor firstComp base) ->
  (0 skipNext : (bound : Nat) -> scanReleaseOrdinals nameEq keyEq nextComp 0 bound base = []) ->
  (normal : GroupNormalization name key world error value nameEq keyEq seed later actor firstComp nextComp n base firstCheck start) ->
  (0 originalActive : supportedActiveAt @{nameEq} actor oldEnd = True) ->
  PlacedBundle name key world error value nameEq keyEq
    (groupSchedule {nameEq} {keyEq} {seed} {later} {owner = actor} {firstComp} {nextComp} base firstCheck
      (RetireEmpty afterFirst) (groupSecondCheck normal) (groupSuffixRun normal)) (transitionCount (episodePrefixTrace source))
groupTerminalPlaced {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {seed} {later} {firstComp} {nextComp}
  {boundary} {afterFirst} source {base} {firstCheck} ready skipNext normal originalActive =
  MkPlacedBundle (OInsert seed Root firstComp) cut member bundleTrail Refl
    (twoBirthPlacedCatalog nameEq keyEq actual (MkRootCatalogEntry cut seed firstComp) (MkRootCatalogEntry (S cut) later nextComp) cut
      (trans (groupCatalog observed) (cong (\c => [MkRootCatalogEntry c seed firstComp, MkRootCatalogEntry (S c) later nextComp])
        (plusZeroRightNeutral cut)))
      (trans (cong (anchorOf nameEq keyEq actual) (sym (plusZeroRightNeutral cut)))
        (trans (groupFirstAnchor observed) (cong Just (sym (releaseCompletesPrefix ready)))))
      (trans (cong (\c => anchorOf nameEq keyEq actual (S c)) (sym (plusZeroRightNeutral cut)))
        (trans (groupLaterAnchor observed) (cong Just (sym (releaseCompletesPrefix ready))))))
  where
    0 cut : Nat
    cut = transitionCount (episodePrefixTrace source)
    0 firstEdge : Transition boundary afterFirst
    firstEdge = Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck
    0 nextEdge : Transition afterFirst (groupAfterSecond normal)
    nextEdge = Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag (groupSecondCheck normal)
    0 actual : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions (episodePrefixTrace source) (MoreTransitions firstEdge (MoreTransitions nextEdge (groupSuffix normal))))
    actual = groupSchedule {nameEq} {keyEq} {seed} {later} {owner = actor} {firstComp} {nextComp} base firstCheck
      (RetireEmpty afterFirst) (groupSecondCheck normal) (groupSuffixRun normal)
    0 observed : GroupForcing name key world error value nameEq keyEq actual
      (MkRootCatalogEntry (cut + 0) seed firstComp) (MkRootCatalogEntry (S (cut + 0)) later nextComp) (S (soleReleaseSlot ready))
    observed = groupForcingFromRelease base ready skipNext firstCheck (RetireEmpty afterFirst) (groupSecondCheck normal) (groupSuffixRun normal)
    0 member : DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value nameEq keyEq
      (appendTransitions (episodePrefixTrace source) (MoreTransitions firstEdge (MoreTransitions nextEdge (groupSuffix normal))))
      (OInsert seed Root firstComp) cut
    member = pairedEpisodeMember source firstCheck (groupSecondCheck normal) (groupSuffix normal)
      (retireTailNoLife actor (groupSuffixRun normal))
      (trans (sym (activeByExtensional nameEq actor (fst (retirePathTerminalFacts (groupPath normal))))) originalActive)
    0 bundleTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (memberBundle member)
    bundleTrail = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep boundary firstEdge (MoreTransitions nextEdge NoTransitions)
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep afterFirst nextEdge NoTransitions
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd (groupAfterSecond normal)))

||| Decode every actual physical birth as a member when the complete trail
||| catalog equals this placed group's catalog. This accepts the native
||| location, not a purported matching ordinal or a pre-existing member.
public export
0 allPhysicalBirthsPlaced : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {cut : Nat} ->
  {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace} ->
  (placement : PlacedBundle name key world error value nameEq keyEq trail cut) ->
  (0 wholeGroup : scanRootCatalog 0 trail = placedRootsAt nameEq keyEq trail cut) ->
  (root : name) -> (component : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert root Root component) trace) ->
  DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value nameEq keyEq trace
    (OInsert root Root component) (locatedActionOrdinal birth)
allPhysicalBirthsPlaced {name} {key} {world} {error} {value} {trace} {nameEq} {keyEq} {trail}
  placement wholeGroup root component birth =
  case scanRootLookupComplete 0 trail (locatedActionOrdinal birth) root component (occurrenceObserved birth) of
    MkRootCatalogContains item found samePlace sameAction =>
      replace {p = \action => DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value nameEq keyEq trace
        action (locatedActionOrdinal birth)} sameAction
        (replace {p = DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value nameEq keyEq trace
          (OInsert (catalogRoot item) Root (catalogComponent item))} samePlace
          (placedCatalogCoverage placement item (replace {p = Elem item} wholeGroup found)))

||| Group-wide equality on the two-birth domain, with the exact native
||| catalog and observed anchor equations already derived by the producer.
export
0 groupCatalogAtCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, last : SystemState name key value world error} -> {trace : Transitions initial last} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {cut : Nat} ->
  {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace} ->
  {first, second : RootCatalogEntry name key world error value} ->
  GroupForcing name key world error value nameEq keyEq trail first second cut ->
  scanRootCatalog 0 trail = placedRootsAt nameEq keyEq trail cut
groupCatalogAtCut {nameEq} {keyEq} {trail} {first} {second} {cut} observed = trans (groupCatalog observed)
  (twoBirthPlacedCatalog nameEq keyEq trail first second cut (groupCatalog observed) (groupFirstAnchor observed) (groupLaterAnchor observed))

||| Complete physical output coverage of the scoped two-root normalizer.
||| Every reached native root birth gets its own occurrence and bounds.
public export
0 groupTerminalCoverage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor, seed, later : name} ->
  {firstComp, nextComp : Component key value world error} -> {n : Nat} ->
  {initial, boundary, afterFirst, oldEnd : SystemState name key value world error} -> {oldTrace : Transitions initial oldEnd} ->
  (source : ReleaseEpisode name key world error value nameEq keyEq actor firstComp initial boundary) ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (episodePrefixTrace source)} ->
  {start : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldTrace} ->
  {0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)} ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq actor firstComp base) ->
  (0 skipNext : (bound : Nat) -> scanReleaseOrdinals nameEq keyEq nextComp 0 bound base = []) ->
  (normal : GroupNormalization name key world error value nameEq keyEq seed later actor firstComp nextComp n base firstCheck start) ->
  (0 originalActive : supportedActiveAt @{nameEq} actor oldEnd = True) ->
  (root : name) -> (component : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert root Root component)
    (appendTransitions (episodePrefixTrace source) (MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
      (MoreTransitions (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag (groupSecondCheck normal)) (groupSuffix normal))))) ->
  DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value nameEq keyEq
    (appendTransitions (episodePrefixTrace source) (MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
      (MoreTransitions (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag (groupSecondCheck normal)) (groupSuffix normal))))
    (OInsert root Root component) (locatedActionOrdinal birth)
groupTerminalCoverage {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {seed} {later} {firstComp} {nextComp}
  {afterFirst} source {base} {firstCheck} ready skipNext normal originalActive root component birth =
  allPhysicalBirthsPlaced (groupTerminalPlaced source ready skipNext normal originalActive)
    (trans (groupCatalogAtCut (groupForcingFromRelease base ready skipNext firstCheck (RetireEmpty afterFirst)
      (groupSecondCheck normal) (groupSuffixRun normal)))
      (cong (placedRootsAt nameEq keyEq (groupSchedule {nameEq} {keyEq} {seed} {later} {owner = actor} {firstComp} {nextComp}
        base firstCheck (RetireEmpty afterFirst) (groupSecondCheck normal) (groupSuffixRun normal))) (sym (releaseCompletesPrefix ready))))
    root component birth

||| Both phases are nonvacuously applicable: the first is KeyForces and
||| the second is OrderForces from that same actual earlier catalog seed.
export
0 groupForcedWitnesses : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, last : SystemState name key value world error} -> {trace : Transitions initial last} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {cut : Nat} ->
  {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace} ->
  {first, second : RootCatalogEntry name key world error value} ->
  GroupForcing name key world error value nameEq keyEq trail first second cut ->
  (ForcedOnTrace nameEq keyEq trail (catalogOrdinal first), ForcedOnTrace nameEq keyEq trail (catalogOrdinal second))
groupForcedWitnesses {trail} {first} {second} observed =
  case trans (cong (map catalogOrdinal) (groupCatalog observed)) Refl of
    positions =>
      (KeyForces (replace {p = Elem (catalogOrdinal first)} (sym positions) Here) (groupFirstSeed observed),
       OrderForces (KeyForces (replace {p = Elem (catalogOrdinal first)} (sym positions) Here) (groupFirstSeed observed))
         (replace {p = Elem (catalogOrdinal second)} (sym positions) (There Here)) (groupStrictOrder observed))
