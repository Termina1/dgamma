module DGamma.L2R21Terminal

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

%default total
%unbound_implicits off

||| Make the first member from the actually checked insertion, with one
||| exact KeyReleased reason and no assumed prior root history.
public export
0 singletonEpisodeMember : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor, root : name} -> {component : Component key value world error} ->
  {initial, boundary, afterRoot, last : SystemState name key value world error} ->
  (source : ReleaseEpisode name key world error value nameEq keyEq actor component initial boundary) ->
  (0 inserted : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) boundary = Just (OInsertTag, afterRoot)) ->
  (suffix : Transitions afterRoot last) -> (0 noLater : NoLifecycleBy actor suffix) ->
  (0 active : supportedActiveAt @{nameEq} actor last = True) ->
  DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value nameEq keyEq
    (appendTransitions (episodePrefixTrace source) (MoreTransitions (Fired nameEq keyEq (OInsert root Root component)
      OInsertTag inserted) suffix)) (OInsert root Root component) (transitionCount (episodePrefixTrace source))
singletonEpisodeMember {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {root} {component}
  {boundary} {afterRoot} source inserted suffix noLater active =
  DGamma.L2R3AttachedGap.MkAttachedBundleOccurrence actor (attachBirthBody source bundle suffix ordered installed noLater active)
    boundary (releaseCore source) (episodeOwnedCore source) bundle ordered Refl
    (MkLocatedActionOccurrence boundary afterRoot NoTransitions insertedEdge NoTransitions Refl Refl)
    (transitionCount (episodePrefixTrace source)) (episodePhysicalCut source)
    (sym (plusZeroRightNeutral (transitionCount (episodePrefixTrace source)))) reflexive
    (gapHeadPositive (transitionCount (episodePrefixTrace source)) 0)
  where
    0 insertedEdge : Transition boundary afterRoot
    insertedEdge = Fired nameEq keyEq (OInsert root Root component) OInsertTag inserted
    0 bundle : Transitions boundary afterRoot
    bundle = MoreTransitions insertedEdge NoTransitions
    0 ordered : DGamma.L2R3Attached.OrderedForcedRootBundle nameEq actor (releaseCore source) [] bundle
    ordered = DGamma.L2R3Attached.ForcedBundleStep root component insertedEdge NoTransitions Refl
      (DGamma.L2R3Attached.KeyReleased (episodeLocalRelease source)) DGamma.L2R3Attached.ForcedBundleEnd
    0 installed : InstalledTrace name key world error value nameEq keyEq actor bundle
    installed = InstalledStep (OInsert root Root component) OInsertTag inserted NoTransitions
      (installedAtTraceEnd (episodeInstalledCore source))
      (InstalledEnd (installedAfterNonLife nameEq keyEq actor (OInsert root Root component) OInsertTag boundary afterRoot
        Refl inserted (installedAtTraceEnd (episodeInstalledCore source))))
||| All, not just some, catalog births at a scoped singleton release cut.
public export
0 singletonPlacedCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (root : name) -> (component : Component key value world error) -> (cut : Nat) ->
  (0 wholeCatalog : scanRootCatalog 0 trail = [MkRootCatalogEntry cut root component]) ->
  (0 anchor : anchorOf nameEq keyEq trail cut = Just cut) ->
  [MkRootCatalogEntry cut root component] = placedRootsAt nameEq keyEq trail cut
singletonPlacedCatalog nameEq keyEq trail root component cut wholeCatalog anchor =
  sym (trans (cong (filter (\entry => anchorOf nameEq keyEq trail (catalogOrdinal entry) == Just cut)) wholeCatalog)
    (retain (\entry => anchorOf nameEq keyEq trail (catalogOrdinal entry) == Just cut)
      (MkRootCatalogEntry cut root component) (rewrite anchor in sameCut cut)))
  where
    0 sameCut : (n : Nat) -> (n == n) = True
    sameCut Z = Refl
    sameCut (S n) = sameCut n
    0 retain : {a : Type} -> (test : a -> Bool) -> (item : a) -> (0 yes : test item = True) ->
      filter test [item] = [item]
    retain test item yes = rewrite yes in Refl
