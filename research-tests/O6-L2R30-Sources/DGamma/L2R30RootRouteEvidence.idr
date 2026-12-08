module DGamma.L2R30RootRouteEvidence

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.Interfaces
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R7PlacedCoverage
import DGamma.L2R8NativeWords
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R20RetireScans
import DGamma.L2R23SelectedMaximum
import DGamma.L2R26WordBirth
import DGamma.L2R27ReleaseMaximum
import DGamma.L2R30ReleaseRoutes
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact consecutive native root positions from the actual checked suffix
||| inventory. The proof of correspondence is separate from this fold.
public export
rootSpecCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  Nat -> List (name, Component key value world error) -> List (RootCatalogEntry name key world error value)
rootSpecCatalog offset [] = []
rootSpecCatalog offset ((root, comp) :: tail) = MkRootCatalogEntry offset root comp :: rootSpecCatalog (S offset) tail

||| Birth-only route => exact catalog AND no removals, at arbitrary
||| observing component, start ordinal and cutoff. Derived from the edges.
export
0 rootRouteScans : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {roots : List (name, Component key value world error)} ->
  {source, final : SystemState name key value world error} ->
  (reader : DecEq name) -> (keys : DecEq key) -> (observe : Component key value world error) -> (offset, bound : Nat) ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots source final) ->
  (scanRootCatalog offset (nativeTrailOfChain (rootRouteTrace route)) = rootSpecCatalog offset roots,
   scanReleaseOrdinals reader keys observe offset bound (nativeTrailOfChain (rootRouteTrace route)) = [])
rootRouteScans reader keys observe offset bound RootsDone = (Refl, Refl)
rootRouteScans reader keys observe offset bound (RootStep root comp native tail) =
  case rootRouteScans reader keys observe (S offset) bound tail of
    (catalog, quiet) => (cong (MkRootCatalogEntry offset root comp ::) catalog,
      rewrite andNever (offset < bound) in quiet)
  where
    0 andNever : (b : Bool) -> b && False = False
    andNever False = Refl
    andNever True = Refl

||| The actual root-only tail preserves owner installation at every cut.
||| No target activity is inferred from formation of an ordered catalog.
export
0 installedOverRootRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner : name) -> {roots : List (name, Component key value world error)} ->
  {source, final : SystemState name key value world error} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots source final) ->
  (0 ready : installedAt @{ne} owner source = True) ->
  InstalledTrace name key world error value ne ke owner (rootRouteTrace route)
installedOverRootRoute ne ke owner RootsDone ready = InstalledEnd ready
installedOverRootRoute ne ke owner {source} (RootStep {middle} root comp checked tail) ready =
  InstalledStep (OInsert root Root comp) OInsertTag checked (rootRouteTrace tail) ready
    (installedOverRootRoute ne ke owner tail (installedAfterNonLife ne ke owner (OInsert root Root comp) OInsertTag source middle Refl checked ready))

||| Once a genuinely consumed seed is in the local history, any remaining
||| checked root-only route can use the production EarlierForcedRoot reason.
export
0 orderedBarrierRootRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor, seed : name) ->
  {first, boundary, source, final : SystemState name key value world error} ->
  (core : Transitions first boundary) -> {seen : List name} -> (0 present : Elem seed seen) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots source final) ->
  DGamma.CP3.OrderedForcedRootBundle ne actor core seen (rootRouteTrace route)
orderedBarrierRootRoute ne ke actor seed core present RootsDone = DGamma.CP3.ForcedBundleEnd
orderedBarrierRootRoute ne ke actor seed core present (RootStep root comp checked tail) =
  DGamma.CP3.ForcedBundleInsert root comp (Fired ne ke (OInsert root Root comp) OInsertTag checked) (rootRouteTrace tail) Refl
    (DGamma.CP3.EarlierForcedRoot {earlier = seed} present) (orderedBarrierRootRoute ne ke actor seed core (There present) tail)

||| Open the production attachment with an authentic last-child release.
||| No local history is accepted at this interface: it starts empty and
||| exactly the first native root consumes the concrete key witness.
export
0 orderedReleasedRootRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor, seed : name) -> (comp : Component key value world error) ->
  {first, boundary, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke actor comp first boundary) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) boundary final) ->
  DGamma.CP3.OrderedForcedRootBundle ne actor (releaseCore episode) [] (rootRouteTrace route)
orderedReleasedRootRoute ne ke actor seed comp episode (RootStep _ _ checked tail) =
  DGamma.CP3.ForcedBundleInsert seed comp (Fired ne ke (OInsert seed Root comp) OInsertTag checked) (rootRouteTrace tail) Refl
    (DGamma.CP3.KeyReleased (productionRelease (episodeLocalRelease episode)))
    (orderedBarrierRootRoute ne ke actor seed (releaseCore episode) Here tail)

||| Unlike the caller's scan cutoff, this bound is the physical end of the
||| tape. It applies to every root's releases, including past catalog roots.
export
0 releaseBeforePhysicalEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) -> (offset, bound : Nat) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (ord : Nat) -> (0 found : Elem ord (scanReleaseOrdinals ne ke comp offset bound trail)) -> LT ord (transitionCount run + offset)
releaseBeforePhysicalEnd ne ke comp offset bound (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) ord found = absurd found
releaseBeforePhysicalEnd ne ke comp offset bound
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired sourceNe sourceKe action tag checked) rest tail) ord found =
  observe ((offset < bound) && ownChildReleaseStep ne ke comp source action) Refl found
  where
    0 under : (stepCount, afterN : Nat) -> LTE afterN (stepCount + afterN)
    under Z afterN = reflexive
    under (S n) afterN = lteSuccRight (under n afterN)
    0 later : (n : Nat) -> Elem n (scanReleaseOrdinals ne ke comp (S offset) bound tail) ->
      LT n (S (transitionCount rest + offset))
    later n seen = replace {p = LT n} (sym (plusSuccRightSucc (transitionCount rest) offset))
      (releaseBeforePhysicalEnd ne ke comp (S offset) bound tail n seen)
    0 headOrLater : (n : Nat) -> Elem n (offset :: scanReleaseOrdinals ne ke comp (S offset) bound tail) ->
      LT n (S (transitionCount rest + offset))
    headOrLater _ Here = LTESucc (under (transitionCount rest) offset)
    headOrLater n (There seen) = later n seen
    0 observe : (bit : Bool) -> (0 measured : ((offset < bound) && ownChildReleaseStep ne ke comp source action) = bit) ->
      (0 actual : Elem ord (scanReleaseOrdinals ne ke comp offset bound
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired sourceNe sourceKe action tag checked) rest tail))) ->
      LT ord (S (transitionCount rest + offset))
    observe False measured actual = later ord (replace {p = Elem ord} (rewrite measured in Refl) actual)
    observe True measured actual = headOrLater ord (replace {p = Elem ord} (rewrite measured in Refl) actual)

||| Any root-only continuation preserves the exact entire earlier release
||| scan, even for later catalog roots with their own earlier key overlaps.
export
0 releaseScanAcrossRootRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (component : Component key value world error) -> (offset, bound : Nat) ->
  {first, boundary, last : SystemState name key value world error} -> {pre : Transitions first boundary} ->
  (prefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots boundary last) ->
  scanReleaseOrdinals ne ke component offset bound (appendAvailability prefixTrail (nativeTrailOfChain (rootRouteTrace route))) =
  scanReleaseOrdinals ne ke component offset bound prefixTrail
releaseScanAcrossRootRoute ne ke component offset bound {pre} prefixTrail route =
  trans (snd (retireNativeScanAppend ne ke component offset bound prefixTrail (nativeTrailOfChain (rootRouteTrace route))))
    (rewrite snd (rootRouteScans ne ke component (transitionCount pre + offset) bound route) in
      appendNilRightNeutral (scanReleaseOrdinals ne ke component offset bound prefixTrail))

||| The first attached root is decoded at the exact physical release cut,
||| regardless of earlier root catalog entries in the actual prefix.
export
0 firstRootAfterNativeStem : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (comp : Component key value world error) ->
  {first, boundary, last : SystemState name key value world error} -> {pre : Transitions first boundary} ->
  (prefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((root, comp) :: roots) boundary last) ->
  Elem (MkRootCatalogEntry (transitionCount pre) root comp)
    (scanRootCatalog 0 (appendAvailability prefixTrail (nativeTrailOfChain (rootRouteTrace route))))
firstRootAfterNativeStem ne ke root comp {pre} prefixTrail {roots} route =
  replace {p = Elem (MkRootCatalogEntry (transitionCount pre) root comp)}
    (sym (trans (fst (retireNativeScanAppend ne ke comp 0 (transitionCount pre) prefixTrail (nativeTrailOfChain (rootRouteTrace route))))
      (cong (scanRootCatalog 0 prefixTrail ++) (trans
        (fst (rootRouteScans ne ke comp (transitionCount pre + 0) 0 route))
        (cong (\off => MkRootCatalogEntry off root comp :: rootSpecCatalog (S off) roots) (plusZeroRightNeutral (transitionCount pre)))))))
    (appendHead (scanRootCatalog 0 prefixTrail))
  where
    0 appendHead : (earlier : List (RootCatalogEntry name key world error value)) ->
      Elem (MkRootCatalogEntry (transitionCount pre) root comp)
        (earlier ++ (MkRootCatalogEntry (transitionCount pre) root comp :: rootSpecCatalog (S (transitionCount pre)) roots))
    appendHead [] = Here
    appendHead (_ :: tail) = There (appendHead tail)

||| Every root at/after the first post-stem birth inherits the final
||| physical release maximum, even with multiple independent earlier key
||| releases and previous catalog roots. The only seed premise is an
||| actual hit on the original owned stem, at its final edge.
export
0 inheritedLastCutForRootRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (comp : Component key value world error) ->
  {first, boundary, last : SystemState name key value world error} -> {pre : Transitions first boundary} ->
  (prefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((root, comp) :: roots) boundary last) ->
  (release, ordinal : Nat) -> (0 counts : transitionCount pre = S release) ->
  (0 included : (transitionCount pre <= ordinal) = True) ->
  (0 hit : Elem release (scanReleaseOrdinals ne ke comp 0 (transitionCount pre) prefixTrail)) ->
  anchorOf ne ke (appendAvailability prefixTrail (nativeTrailOfChain (rootRouteTrace route))) ordinal = Just (S release)
inheritedLastCutForRootRoute {name} {key} {world} {error} {value} ne ke root comp {pre} prefixTrail route release ordinal counts included hit =
  attainedReleaseMaximum release (concatMap scan (filter keep inventory))
    (nativeFlattenBound scan (\n => LTE n release) (filter keep inventory) bound)
    (nativeFlattenHit scan (filter keep inventory) (MkRootCatalogEntry (transitionCount pre) root comp)
      (filterMemberObserved keep (MkRootCatalogEntry (transitionCount pre) root comp)
        (firstRootAfterNativeStem ne ke root comp prefixTrail route) True included Refl) release
      (replace {p = Elem release} (sym (releaseScanAcrossRootRoute ne ke comp 0 (transitionCount pre) prefixTrail route)) hit))
  where
    keep : RootCatalogEntry name key world error value -> Bool
    keep entry = catalogOrdinal entry <= ordinal
    scan : RootCatalogEntry name key world error value -> List Nat
    scan entry = scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry)
      (appendAvailability prefixTrail (nativeTrailOfChain (rootRouteTrace route)))
    0 inventory : List (RootCatalogEntry name key world error value)
    inventory = scanRootCatalog 0 (appendAvailability prefixTrail (nativeTrailOfChain (rootRouteTrace route)))
    0 unSucc : {x, y : Nat} -> LT x (S y) -> LTE x y
    unSucc (LTESucc earlier) = earlier
    0 bound : (rootEntry : RootCatalogEntry name key world error value) -> (0 kept : Elem rootEntry (filter keep inventory)) ->
      (n : Nat) -> (0 found : Elem n (scan rootEntry)) -> LTE n release
    bound rootEntry kept n found = unSucc (replace {p = LT n}
      (trans (plusZeroRightNeutral (transitionCount pre)) counts)
      (releaseBeforePhysicalEnd ne ke (catalogComponent rootEntry) 0 (catalogOrdinal rootEntry) prefixTrail n
        (replace {p = Elem n} (releaseScanAcrossRootRoute ne ke (catalogComponent rootEntry) 0 (catalogOrdinal rootEntry) prefixTrail route) found)))

||| Located frozen production block on the arbitrary actual root-only
||| continuation of one authentic release episode. The final supported
||| activity remains a separate explicit premise, not assumed by attachment.
export
0 releasedRootRouteBlock : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor, seed : name) -> (comp : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke actor comp initial boundary) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) boundary final) ->
  (0 active : supportedActiveAt @{ne} actor final = True) ->
  LocatedOpenEpisodeBlock name key world error value ne ke actor (appendTransitions (episodePrefixTrace episode) (rootRouteTrace route))
releasedRootRouteBlock ne ke actor seed comp {final} episode route active =
  MkLocatedOpenEpisodeBlock (beforeBegin episode) (afterBegin episode) final
    (priorToBegin episode) (checkedBegin episode) (appendTransitions (releaseCore episode) (rootRouteTrace route))
    (appendInstalledTrace (releaseCore episode) (rootRouteTrace route) (episodeInstalledCore episode)
      (installedOverRootRoute ne ke actor route (installedAtTraceEnd (episodeInstalledCore episode))))
    (ActorWithForcedRoots (releaseCore episode) (productionCore (episodeOwnedCore episode)) (rootRouteTrace route)
      (orderedReleasedRootRoute ne ke actor seed comp episode route))
    NoTransitions (noPriorLife episode) NoLifecycleByEnd active
    (trans (cong (\body => appendTransitions (priorToBegin episode) (MoreTransitions (beginTransition (checkedBegin episode)) body))
      (identity (appendTransitions (releaseCore episode) (rootRouteTrace route))))
      (sym (appendTransitionsAssociative (priorToBegin episode)
        (MoreTransitions (beginTransition (checkedBegin episode)) (releaseCore episode)) (rootRouteTrace route))))
  where
    0 identity : {source, end : SystemState name key value world error} ->
      (run : Transitions source end) -> appendTransitions run NoTransitions = run
    identity NoTransitions = Refl
    identity (MoreTransitions step rest) = cong (MoreTransitions step) (identity rest)
