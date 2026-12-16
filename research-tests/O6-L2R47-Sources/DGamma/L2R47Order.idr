module DGamma.L2R47Order

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R35LeafSuffix
import DGamma.L2R33NativeCoverage
import DGamma.L2R39ReleaseCoverage
import DGamma.L2R39ParentStem
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45Survivor
import DGamma.L2R45Roots
import DGamma.L2R33LeafBlocks
import DGamma.L2R27Program
import DGamma.L2R36SiblingCells
import DGamma.L2R38Root4Frame
import DGamma.L2R38Root45Cells
import DGamma.L2R39CellReadback
import DGamma.L2R39RosterActivity
import DGamma.L2R39LeafBlock
import DGamma.L2R30LeafFrames
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R34Schedule
import DGamma.L2R39ExtendedWindow
import DGamma.L2R47Route
import DGamma.L2R47LeafWindows
import DGamma.L2R47ParentWindow

%default total
%unbound_implicits off

||| Expose the checked physical trace before this exact located Begin.
||| The cut state is dependent on its own prefix, not supplied separately.
public export
0 windowStartCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {0 first, end : SystemState name key value world error} -> {0 whole : Transitions first end} ->
  (old : LocatedOpenEpisodeBlock name key world error value ne ke actor whole) ->
  (cut : SystemState name key value world error ** Transitions first cut)
windowStartCut old = (blockPreStart old ** traceBeforeBlock old)

||| Expose the prefix through Begin and the whole located body, so the
||| next window can use the actual intervening checked segment.
public export
0 windowThroughCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {0 first, end : SystemState name key value world error} -> {0 whole : Transitions first end} ->
  (old : LocatedOpenEpisodeBlock name key world error value ne ke actor whole) ->
  (cut : SystemState name key value world error ** Transitions first cut)
windowThroughCut old = (blockEnd old ** appendTransitions (traceBeforeBlock old)
  (MoreTransitions (beginTransition (blockOpening old)) (blockBody old)))

||| A singleton's located physical cuts compute from its own two
||| checked edges. Reframing preserves those cuts and traces by design.
export
0 readSingletonCuts : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {0 first, start, finish, end : SystemState name key value world error} ->
  (past : Transitions first start) ->
  (life : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [actor] start finish) ->
  (future : Transitions finish end) ->
  (0 noEarly : NoLifecycleBy actor past) -> (0 noLate : NoLifecycleBy actor future) ->
  (0 finishInstalled : installedAt @{ne} actor finish = True) -> (0 finalActive : supportedActiveAt @{ne} actor end = True) ->
  {0 actual : Transitions first end} ->
  (0 exact : appendTransitions past (appendTransitions (leafLifeTrace ne ke life) future) = actual) ->
  (windowStartCut (reframePhysicalBlock (positionSingletonLeaf ne ke actor past life future noEarly noLate finishInstalled finalActive) exact) = (start ** past),
   windowThroughCut (reframePhysicalBlock (positionSingletonLeaf ne ke actor past life future noEarly noLate finishInstalled finalActive) exact) =
     (finish ** appendTransitions past (leafLifeTrace ne ke life)))
readSingletonCuts ne ke _ past (LeafLifeThen _ _ _ LeafLifeDone) future noEarly noLate finishInstalled finalActive exact = (Refl, Refl)

||| Consume readbacks to native cuts and their physical connecting
||| segment; the resulting BlockBefore stores that actual segment.
export
0 orderByPhysicalGap : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {lo, hi : name} ->
  {0 first, end, lower, upper : SystemState name key value world error} ->
  {0 whole : Transitions first end} ->
  (old : LocatedOpenEpisodeBlock name key world error value ne ke lo whole) ->
  (next : LocatedOpenEpisodeBlock name key world error value ne ke hi whole) ->
  (from : Transitions first lower) -> (upto : Transitions first upper) ->
  (0 readsOld : windowThroughCut old = (lower ** from)) ->
  (0 readsNew : windowStartCut next = (upper ** upto)) ->
  (gap : Transitions lower upper) -> (0 physical : upto = appendTransitions from gap) ->
  BlockBefore name key world error value ne ke whole lo hi old next
orderByPhysicalGap {lower} {upper} old next from upto readsOld readsNew gap physical =
  fromGrowth (replace {p = \start => growth start (windowStartCut next)} (sym readsOld)
    (replace {p = growth (lower ** from)} (sym readsNew) (gap ** physical)))
  where
    0 growth : ((cut : SystemState name key value world error ** Transitions first cut)) ->
      ((cut : SystemState name key value world error ** Transitions first cut)) -> Type
    growth (fromCut ** fromPrefix) (toCut ** toPrefix) =
      (steps : Transitions fromCut toCut ** toPrefix = appendTransitions fromPrefix steps)
    0 fromGrowth : growth (windowThroughCut old) (windowStartCut next) ->
      BlockBefore name key world error value ne ke whole lo hi old next
    fromGrowth (between ** exact) =
      MkBlockBefore between (trans (cong (\segment => appendTransitions segment opening) exact)
        (appendTransitionsAssociative completePast between opening))
      where
        0 completePast : Transitions first (blockEnd old)
        completePast = appendTransitions (traceBeforeBlock old) (MoreTransitions (beginTransition (blockOpening old)) (blockBody old))
        0 opening : Transitions (blockPreStart next) (blockStart next)
        opening = MoreTransitions (beginTransition (blockOpening next)) NoTransitions

||| Read the actual located singleton 3's start and full-body cut on
||| the R44 return after the real preceding checked segments.
export
0 returnedChildCuts :
  (windowStartCut returnedChild3Window = ((canonicalDestination siblingReadySource siblingReturned) ** (appendTransitions siblingPrefix (releaseRouteTrace siblingBARoute))),
   windowThroughCut returnedChild3Window = ((earlyApplicationFinal canonicalNeutralFinish) ** canonicalChildTape))
returnedChildCuts = (Refl, Refl)

||| The suffix after Parent0's complete attached body is the actual
||| physical gap to the cut at which Child3 begins. It is not replaced
||| by an empty gap based on the actor order.
export
0 parentGrowthToChild :
  (gap : Transitions (blockEnd returnedParentWindow) (canonicalDestination siblingReadySource siblingReturned) **
   appendTransitions siblingPrefix (releaseRouteTrace siblingBARoute) =
     appendTransitions (DPair.snd (windowThroughCut returnedParentWindow)) gap)
parentGrowthToChild = ownedSuffix (productionTailBlock parentOnReturnedBase)
  where
    0 ownedSuffix : {0 cut : SystemState Nat Bool (\key => Unit) Unit String} ->
      {0 past : Transitions (siblingState 0) cut} ->
      (old : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 past) ->
      (gap : Transitions (blockEnd old) cut ** past = appendTransitions (DPair.snd (windowThroughCut old)) gap)
    ownedSuffix old = (traceAfterBlock old **
      trans (sym (blockDecomposition old)) (sym (appendTransitionsAssociative (traceBeforeBlock old)
        (MoreTransitions (beginTransition (blockOpening old)) (blockBody old)) (traceAfterBlock old))))

||| Parent0's attached body precedes the independent Child3 window on
||| the exact returned tape, through its actual post-body gap.
export
0 returned03Gap : BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
  canonicalRootsTape 0 3 returnedParentWindow returnedChild3Window
returned03Gap = orderByPhysicalGap returnedParentWindow returnedChild3Window
  (DPair.snd (windowThroughCut returnedParentWindow)) (appendTransitions siblingPrefix (releaseRouteTrace siblingBARoute))
  Refl (fst returnedChildCuts) (DPair.fst parentGrowthToChild) (DPair.snd parentGrowthToChild)
