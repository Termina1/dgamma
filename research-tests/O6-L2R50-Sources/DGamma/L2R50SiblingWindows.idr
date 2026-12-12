module DGamma.L2R50SiblingWindows

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R33LeafBlocks
import DGamma.L2R33NativeCoverage
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R36SiblingCells
import DGamma.L2R38Root4Frame
import DGamma.L2R38Root45Cells
import DGamma.L2R38SupportRoster
import DGamma.L2R39LeafBlock
import DGamma.L2R39CellReadback
import DGamma.L2R39ExtendedWindow
import DGamma.L2R39ParentStem
import DGamma.L2R39RosterActivity
import DGamma.L2R47Route
import DGamma.L2R47Order
import DGamma.L2R47ParentWindow
import DGamma.L2R48BoundWindows
import DGamma.L2R50OrderedSelection
import DGamma.L2R50SiblingContinuation

%default total
%unbound_implicits off

||| Extend an attached parent by the three independent lives. Read its
||| actual post-body gap to the first continuation cut from the same
||| selected block, without re-observing the parent on a closed tape.
export
0 growSiblingParent : {0 cut : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions (siblingState 0) cut) -> (lives : SiblingLives cut) ->
  (old : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 past) ->
  (0 absent : NoLifecycleBy 0 (appendTransitions (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives))
    (appendTransitions (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fourLife lives))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fiveLife lives))))) ->
  (0 active : supportedActiveAt @{fst fixtureDictionaries} 0 (afterFive lives) = True) ->
  (extended : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (extendSiblingBase past lives) **
    gap : Transitions (blockEnd extended) cut **
    past = appendTransitions (DPair.snd (windowThroughCut extended)) gap)
growSiblingParent past lives old absent active =
  (nativeParentExtension old (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fourLife lives))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fiveLife lives)) absent active **
  traceAfterBlock old **
  trans (sym (blockDecomposition old))
    (sym (appendTransitionsAssociative (traceBeforeBlock old)
      (MoreTransitions (beginTransition (blockOpening old)) (blockBody old)) (traceAfterBlock old))))

||| Only Parent0 occupies a lifecycle position before the continuation;
||| prove the exclusion by real routed coverage, not a word lookup.
export
0 noOutsideParentBeforeLives : (base : SiblingRouteBasis) -> (actor : Nat) -> (0 apart : Not (actor = 0)) ->
  NoLifecycleBy actor (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base)))
noOutsideParentBeforeLives base actor apart = noOutsideActorLife (noActorInOnly apart)
  (coverRoutedPrefix {order = [0]} Here (returnedRelease base))

||| The Child3 singleton owns the exact splice cut before Root4.
export
0 returnedChildWithNativeCuts : (base : SiblingRouteBasis) -> (lives : SiblingLives (returnedBoundary base)) ->
  (0 childCells : SiblingFinishedCells (afterChild lives)) -> (0 finalCells : Root45Cells (afterFive lives)) ->
  WindowAtNativeCuts 3 (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) lives)
    (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base)))
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives)))
returnedChildWithNativeCuts base lives childCells finalCells =
  locateSingletonWithCuts 3 beforeChild (childLife lives) (appendTransitions fourTrace fiveTrace)
    (noOutsideParentBeforeLives base 3 apart0)
    (appendNoActorLife
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (noActorInOnly apart4) (fourLife lives))
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (noActorInOnly apart5) (fiveLife lives)))
    installedChild (fst (root45RosterActivity (afterFive lives) finalCells 3 (There Here)))
    (sym (trans (appendTransitionsAssociative
      (appendTransitions beforeChild (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives))) fourTrace fiveTrace)
      (appendTransitionsAssociative beforeChild (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives))
        (appendTransitions fourTrace fiveTrace))))
  where
    0 beforeChild : Transitions (siblingState 0) (returnedBoundary base)
    beforeChild = appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))
    0 fourTrace : Transitions (afterChild lives) (afterFour lives)
    fourTrace = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fourLife lives)
    0 fiveTrace : Transitions (afterFour lives) (afterFive lives)
    fiveTrace = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fiveLife lives)
    0 apart0 : Not (the Nat 3 = 0)
    apart0 Refl impossible
    0 apart4 : Not (the Nat 3 = 4)
    apart4 Refl impossible
    0 apart5 : Not (the Nat 3 = 5)
    apart5 Refl impossible
    0 installedChild : installedAt @{fst fixtureDictionaries} 3 (afterChild lives) = True
    installedChild = snd (activeInstalledAtFromCell (fst fixtureDictionaries) 3 (afterChild lives)
      (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
      (finishedChildCell childCells) Refl)

||| Locate Root4 on precisely the nominated continuation, sharing
||| Child3's through-cut and Root5's start cut by construction.
export
0 returnedFourWithNativeCuts : (base : SiblingRouteBasis) -> (lives : SiblingLives (returnedBoundary base)) ->
  (0 rootFour : Root4Frame (afterChild lives) (afterFour lives)) -> (0 finalCells : Root45Cells (afterFive lives)) ->
  WindowAtNativeCuts 4 (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) lives)
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives)))
    (appendTransitions (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fourLife lives)))
returnedFourWithNativeCuts base lives rootFour finalCells = locatePenultimateWithCuts 4
  (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base)))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives)))
  (fourLife lives) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fiveLife lives))
  (appendNoActorLife (noOutsideParentBeforeLives base 4 apart0)
    (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 4 (noActorInOnly apart3) (childLife lives)))
  (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 4 (noActorInOnly apart5) (fiveLife lives))
  installedFour (fst (root45RosterActivity (afterFive lives) finalCells 4 (There (There Here))))
  where
    0 apart0 : Not (the Nat 4 = 0)
    apart0 Refl impossible
    0 apart3 : Not (the Nat 4 = 3)
    apart3 Refl impossible
    0 apart5 : Not (the Nat 4 = 5)
    apart5 Refl impossible
    0 installedFour : installedAt @{fst fixtureDictionaries} 4 (afterFour lives) = True
    installedFour = snd (activeInstalledAtFromCell (fst fixtureDictionaries) 4 (afterFour lives)
      (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Active id EmptyView))
      (root4CheckedActive rootFour) Refl)

||| Root5 has the final empty post-window at the return's own finish.
export
0 returnedFiveWithNativeCuts : (base : SiblingRouteBasis) -> (lives : SiblingLives (returnedBoundary base)) ->
  (0 finalCells : Root45Cells (afterFive lives)) ->
  WindowAtNativeCuts 5 (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) lives)
    (appendTransitions (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fourLife lives)))
    (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) lives)
returnedFiveWithNativeCuts base lives finalCells = locateTerminalWithCuts 5
  (appendTransitions (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base)))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives)))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fourLife lives)))
  (fiveLife lives)
  (appendNoActorLife (appendNoActorLife (noOutsideParentBeforeLives base 5 apart0)
    (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (noActorInOnly apart3) (childLife lives)))
    (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (noActorInOnly apart4) (fourLife lives)))
  (snd (root45RosterActivity (afterFive lives) finalCells 5 (There (There (There Here)))))
  (fst (root45RosterActivity (afterFive lives) finalCells 5 (There (There (There Here)))))
  where
    0 apart0 : Not (the Nat 5 = 0)
    apart0 Refl impossible
    0 apart3 : Not (the Nat 5 = 3)
    apart3 Refl impossible
    0 apart4 : Not (the Nat 5 = 4)
    apart4 Refl impossible

||| Build all six order pairs on one producer-owned selection. Parent0
||| brings its native Child1 release tail; the separate Child3, Root4 and
||| Root5 windows are located together with their exact adjacent cuts.
export
0 returnedOrderOnContinuation : (base : SiblingRouteBasis) -> (lives : SiblingLives (returnedBoundary base)) ->
  OrderedFour (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) lives)
returnedOrderOnContinuation base lives = case observeSiblingLives lives (returnedBoundaryCells base) of
  (childCells, fourthFrame, finalCells) => fromObserved childCells fourthFrame finalCells
  where
    0 before3 : Transitions (siblingState 0) (returnedBoundary base)
    before3 = appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))
    0 through3 : Transitions (siblingState 0) (afterChild lives)
    through3 = appendTransitions before3 (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives))
    0 through4 : Transitions (siblingState 0) (afterFour lives)
    through4 = appendTransitions through3 (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fourLife lives))
    0 whole : Transitions (siblingState 0) (afterFive lives)
    whole = extendSiblingBase before3 lives
    0 not03 : Not (the Nat 0 = 3)
    not03 Refl impossible
    0 not04 : Not (the Nat 0 = 4)
    not04 Refl impossible
    0 not05 : Not (the Nat 0 = 5)
    not05 Refl impossible
    0 parentAbsent : NoLifecycleBy 0
      (appendTransitions (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives))
        (appendTransitions (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fourLife lives))
          (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fiveLife lives))))
    parentAbsent = appendNoActorLife
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (noActorInOnly not03) (childLife lives))
      (appendNoActorLife
        (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (noActorInOnly not04) (fourLife lives))
        (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (noActorInOnly not05) (fiveLife lives)))
    0 parentAtRoute : supportedActiveAt @{fst fixtureDictionaries} 0 (returnedBoundary base) = True
    parentAtRoute = fst (activeInstalledAtFromCell (fst fixtureDictionaries) 0 (returnedBoundary base) (siblingFrame 3)
      (trans (returnedBoundaryCells base 0) Refl) Refl)
    0 fromGaps : (0 finalCells : Root45Cells (afterFive lives)) ->
      (c : WindowAtNativeCuts 3 whole before3 through3) ->
      (f : WindowAtNativeCuts 4 whole through3 through4) ->
      (g : WindowAtNativeCuts 5 whole through4 whole) ->
      (z : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 whole **
        gap : Transitions (blockEnd z) (returnedBoundary base) **
        before3 = appendTransitions (DPair.snd (windowThroughCut z)) gap) -> OrderedFour whole
    fromGaps finalCells c f g (z ** afterParent ** sameCut) = orderFromAdjacentWindows
      z (placedWindow c) (placedWindow f) (placedWindow g)
      (orderByPhysicalGap z (placedWindow c) (DPair.snd (windowThroughCut z)) before3 Refl (readsNativeStart c) afterParent sameCut)
      (orderByPhysicalGap (placedWindow c) (placedWindow f) through3 through3
        (readsNativeThrough c) (readsNativeStart f) NoTransitions (sym (appendEmptyFuture through3)))
      (orderByPhysicalGap (placedWindow f) (placedWindow g) through4 through4
        (readsNativeThrough f) (readsNativeStart g) NoTransitions (sym (appendEmptyFuture through4)))
      (orderUnique (root45Linearizes (afterFive lives) finalCells))
    0 fromObserved : (0 childCells : SiblingFinishedCells (afterChild lives)) ->
      (0 fourthFrame : Root4Frame (afterChild lives) (afterFour lives)) -> (0 finalCells : Root45Cells (afterFive lives)) -> OrderedFour whole
    fromObserved childCells fourthFrame finalCells = fromGaps finalCells
      (returnedChildWithNativeCuts base lives childCells finalCells)
      (returnedFourWithNativeCuts base lives fourthFrame finalCells)
      (returnedFiveWithNativeCuts base lives finalCells)
      (growSiblingParent before3 lives (productionTailBlock (attachParentOnRoute (returnedRelease base) parentAtRoute))
        parentAbsent (fst (root45RosterActivity (afterFive lives) finalCells 0 Here)))
