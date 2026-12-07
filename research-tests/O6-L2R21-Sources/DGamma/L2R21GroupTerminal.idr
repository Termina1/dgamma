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
