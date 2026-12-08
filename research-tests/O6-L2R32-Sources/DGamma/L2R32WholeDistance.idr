module DGamma.L2R32WholeDistance

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R8DistanceSearch
import DGamma.L2R21Episode
import DGamma.L2R23ChainWord
import DGamma.L2R23SelectedPhase
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R31CausalAnchor
import DGamma.L2R31EpisodeScan
import DGamma.L2R31QuietPrefix
import DGamma.L2R31TerminalMeasure
import DGamma.L2R32PrefixCausality
import DGamma.L2R32RemovalCatalog
import DGamma.L2R32ReleasePhaseFrame
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Genuine quiet prefix reads an empty release window for ALL its roots.
||| Its actual earlier roots have Nothing anchor, not just a scalar guess.
export
0 quietPrefixAnchorNone : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {common : Transitions initial final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (ordinal : Nat) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value common) ->
  (0 beforeRoster : All (\a => nonRemoveLabel a = True) (chainWord common)) -> anchorOf ne ke base ordinal = Nothing
quietPrefixAnchorNone {name} {key} {world} {error} {value} {common} ne ke ordinal base beforeRoster =
  cong lastReleaseCut (trans
    (concatMapOnMembers (\e => scanReleaseOrdinals ne ke (catalogComponent e) 0 (catalogOrdinal e) base) (const [])
      (filter (\e => catalogOrdinal e <= ordinal) (scanRootCatalog 0 base)) emptyWindow)
    (emptyFold (filter (\e => catalogOrdinal e <= ordinal) (scanRootCatalog 0 base))))
  where
    0 emptyWindow : (e : RootCatalogEntry name key world error value) ->
      (0 present : Elem e (filter (\entry => catalogOrdinal entry <= ordinal) (scanRootCatalog 0 base))) ->
      scanReleaseOrdinals ne ke (catalogComponent e) 0 (catalogOrdinal e) base = []
    emptyWindow e present = trans (releaseScanFromWindow ne ke (catalogComponent e) 0 (catalogOrdinal e) base)
      (noRemoveWindow ne ke (catalogComponent e) 0 (catalogOrdinal e) common beforeRoster)
    0 emptyFold : (items : List (RootCatalogEntry name key world error value)) -> concatMap (const (the (List Nat) [])) items = []
    emptyFold [] = Refl
    emptyFold (_ :: items) = emptyFold items

||| Prefix roots remain uncharged at the reached endpoint, even though
||| later siblings really removed overlapping declarations on this tape.
export
0 quietEarlierRootDistanceZero : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {initial, pivot, final : SystemState name key value world error} ->
  (common : Transitions initial pivot) -> (suffix : Transitions pivot final) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions common suffix)) ->
  (0 beforeRoster : All (\a => nonRemoveLabel a = True) (chainWord common)) ->
  (entry : RootCatalogEntry name key world error value) -> (0 present : Elem entry (scanRootCatalog 0 (nativeTrailOfChain common))) ->
  rootDistance ne ke full (catalogOrdinal entry) = 0
quietEarlierRootDistanceZero ne ke comp common suffix full beforeRoster entry present =
  rewrite trans (nativePrefixAnchor ne ke comp (nativeTrailOfChain common) (nativeTrailOfChain suffix) full
    (catalogOrdinal entry) (catalogBirthBeforeEnd (nativeTrailOfChain common) entry present))
    (quietPrefixAnchorNone ne ke (catalogOrdinal entry) (nativeTrailOfChain common) beforeRoster) in Refl

||| Tail distances reduce to the proved exact inherited targets from R31,
||| with native global split and exact cut transports rather than labels.
export
0 reachedFrameTailZero : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  {initial, final : SystemState name key value world error} -> {whole : Transitions initial final} ->
  {roots : List (name, Component key value world error)} -> {anchor : Nat} ->
  (frame : RoutedReleasePhaseFrame name key world error value ne ke owner seed comp roots whole anchor) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  (entry : RootCatalogEntry name key world error value) -> (0 inTail : Elem entry (rootSpecCatalog anchor ((seed, comp) :: roots))) ->
  rootDistance ne ke full (catalogOrdinal entry) = 0
reachedFrameTailZero ne ke owner seed comp {roots} frame full entry inTail =
  replace {p = \tape => rootDistance ne ke tape (catalogOrdinal entry) = 0} (sym (nativeResearchTapeExact full))
    (replace {p = \run => rootDistance ne ke (nativeTrailOfChain run) (catalogOrdinal entry) = 0} (reachedSplit frame)
      (replace {p = \tape => rootDistance ne ke tape (catalogOrdinal entry) = 0}
        (nativeResearchTapeExact (routedEpisodeTrail ne ke owner comp (reachedEpisode frame) (reachedRoots frame)))
        (releasedEpisodeRootDistanceZero ne ke owner seed comp (reachedEpisode frame) (reachedRoots frame) entry
          (replace {p = \n => Elem entry (rootSpecCatalog n ((seed, comp) :: roots))} (sym (reachedCut frame)) inTail))))

||| Whole OLD scalar zero, not merely suffix vector zero. The earlier
||| prefix contributes explicit zeros because all its anchors are absent.
||| Do not read this as zero-gap, canonical schedule, or old iteration.
export
0 quietRosterTotalDistanceZero : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  {ambient : world} -> {source : Registry name key value world error} ->
  {initial, final : SystemState name key value world error} -> {children : List name} -> {roots : List (name, Component key value world error)} ->
  (common : Transitions initial (MkSystemState ambient source)) ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children ((seed, comp) :: roots) final) ->
  (frame : RoutedReleasePhaseFrame name key world error value ne ke owner seed comp roots (appendTransitions common (releaseRouteTrace route))
    (transitionCount common + length children)) ->
  (0 beforeRoster : All (\a => nonRemoveLabel a = True) (chainWord common)) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions common (releaseRouteTrace route))) ->
  totalDistance ne ke full = 0
quietRosterTotalDistanceZero {name} {key} {world} {error} {value} ne ke owner seed comp {children} {roots} common route frame beforeRoster full =
  allZeroTotal (\e => rootDistance ne ke full (catalogOrdinal e))
    (replace {p = All (\e => rootDistance ne ke full (catalogOrdinal e) = 0)} (sym (nativeCatalogForReleaseSchedule ne ke comp common route full))
      (join (scanRootCatalog 0 (nativeTrailOfChain common)) (rootSpecCatalog (transitionCount common + length children) ((seed, comp) :: roots))
        (quietEarlierRootDistanceZero ne ke comp common (releaseRouteTrace route) full beforeRoster)
        (reachedFrameTailZero ne ke owner seed comp frame full)))
  where
    0 build : (xs : List (RootCatalogEntry name key world error value)) ->
      (0 each : (e : RootCatalogEntry name key world error value) -> (0 there : Elem e xs) -> rootDistance ne ke full (catalogOrdinal e) = 0) ->
      All (\e => rootDistance ne ke full (catalogOrdinal e) = 0) xs
    build [] each = []
    build (x :: xs) each = each x Here :: build xs (\item, there => each item (There there))
    0 join : (xs, ys : List (RootCatalogEntry name key world error value)) ->
      (0 before : (e : RootCatalogEntry name key world error value) -> (0 there : Elem e xs) -> rootDistance ne ke full (catalogOrdinal e) = 0) ->
      (0 after : (e : RootCatalogEntry name key world error value) -> (0 there : Elem e ys) -> rootDistance ne ke full (catalogOrdinal e) = 0) ->
      All (\e => rootDistance ne ke full (catalogOrdinal e) = 0) (xs ++ ys)
    join [] ys before after = build ys after
    join (x :: xs) ys before after = before x Here :: join xs ys (\item, there => before item (There there)) after
