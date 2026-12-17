module DGamma.L2R39ReachedWindows

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33LeafBlocks
import DGamma.L2R33NativeCoverage
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R36PlacedPair
import DGamma.L2R36SiblingCells
import DGamma.L2R38ExactAppend
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R38Root45Append
import DGamma.L2R38ActualRoot45
import DGamma.L2R38Root4Frame
import DGamma.L2R38PairedRoot4Frame
import DGamma.L2R38Root45Cells
import DGamma.L2R38PairedRoot45Cells
import DGamma.L2R39CellReadback
import DGamma.L2R39RosterActivity
import DGamma.L2R39ReturnedParentBlock
import DGamma.L2R39LeafBlock
import DGamma.L2R39ExtendedWindow
import DGamma.L2R39ReleaseCoverage
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The BA path index of Root45Integration, written on the actual run.
public export
0 reachedBA45 : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  Transitions (siblingState 0) (afterReachedLeaf (root5InRoot45 step5))
reachedBA45 run step5 = appendTransitions (appendTransitions (priorReturnedBA run)
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run))))
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root5InRoot45 step5)))

||| This is the complete parent0 episode of the reached 20-edge BA run.
||| Its genuine attached body does not include Child3's own lifecycle.
export
0 reachedParent0Block : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (reachedBA45 run step5)
reachedParent0Block run step5 = extendLocatedWindow (parentBlockAtRelease run)
  (appendTransitions child (appendTransitions leaf4 leaf5)) exact noParent
  (fst (root45RosterActivity _ (reachedRoot45Cells run step5) 0 Here))
  where
    0 base : Transitions (siblingState 0) (routeBAPriorCut run)
    base = appendTransitions siblingPrefix (releaseRouteTrace (routeBAPrior run))
    0 child : Transitions (routeBAPriorCut run) (childBAEnd run)
    child = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childBALife run)
    0 leaf4 : Transitions (childBAEnd run) (afterReachedLeaf (root4Appended run))
    leaf4 = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run))
    0 leaf5 : Transitions (afterReachedLeaf (root4Appended run)) (afterReachedLeaf (root5InRoot45 step5))
    leaf5 = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root5InRoot45 step5))
    0 exact : appendTransitions base (appendTransitions child (appendTransitions leaf4 leaf5)) = reachedBA45 run step5
    exact = sym (trans (appendTransitionsAssociative (appendTransitions base child) leaf4 leaf5)
      (appendTransitionsAssociative base child (appendTransitions leaf4 leaf5)))
    0 not0 : (n : Nat) -> (0 different : Not (the Nat 0 = n)) -> Not (Elem (the Nat 0) [n])
    not0 _ different Here = different Refl
    not0 n different (There beyond) = absurd beyond
    0 noParent : NoLifecycleBy 0 (appendTransitions child (appendTransitions leaf4 leaf5))
    noParent = appendNoActorLife
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (not0 3 (\eq => case eq of Refl impossible)) (childBALife run))
      (appendNoActorLife
        (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (not0 4 (\eq => case eq of Refl impossible)) (reachedLeaf (root4Appended run)))
        (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (not0 5 (\eq => case eq of Refl impossible)) (reachedLeaf (root5InRoot45 step5))))

||| At the actual routed release cut only parent0 has lifecycle edges.
export
0 noEarlyAtRelease : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (who : Nat) -> (0 distinct : Not (who = 0)) ->
  NoLifecycleBy who (appendTransitions siblingPrefix (releaseRouteTrace (routeBAPrior run)))
noEarlyAtRelease run who distinct = noOutsideActorLife (notParent who distinct)
  (appendNativeCoverage (siblingPrefixCovered Here) (releaseRouteCovered [0] (routeBAPrior run)))
  where
    0 notParent : (a : Nat) -> (0 different : Not (a = 0)) -> Not (Elem a [0])
    notParent _ different Here = different Refl
    notParent _ _ (There beyond) = absurd beyond

||| A footprint exclusion supplies the actual singleton roster traversal.
0 outsideOne : {a : Type} -> (x, y : a) -> (0 apart : Not (x = y)) -> Not (Elem x [y])
outsideOne _ _ apart Here = apart Refl
outsideOne _ _ _ (There beyond) = absurd beyond

||| This is the non-vacuous generated Child3 at parent0, not a root-shaped
||| substitute. Its own checked Finish is the source of the installed cell.
export
0 reachedChild3Block : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (reachedBA45 run step5)
reachedChild3Block run step5 = reframePhysicalBlock
  (positionSingletonLeaf (fst fixtureDictionaries) (snd fixtureDictionaries) 3 base (childBALife run)
    (appendTransitions leaf4 leaf5) (noEarlyAtRelease run 3 (\eq => case eq of Refl impossible)) noLate
    (snd (activeInstalledAtFromCell (fst fixtureDictionaries) 3 (childBAEnd run)
      (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
      (finishedChildCell (actualFinishedRegistry (root4PriorPlacement run))) Refl))
    (fst (root45RosterActivity _ (reachedRoot45Cells run step5) 3 (There Here)))) exact
  where
    0 base : Transitions (siblingState 0) (routeBAPriorCut run)
    base = appendTransitions siblingPrefix (releaseRouteTrace (routeBAPrior run))
    0 leaf4 : Transitions (childBAEnd run) (afterReachedLeaf (root4Appended run))
    leaf4 = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run))
    0 leaf5 : Transitions (afterReachedLeaf (root4Appended run)) (afterReachedLeaf (root5InRoot45 step5))
    leaf5 = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root5InRoot45 step5))
    0 exact : appendTransitions base (appendTransitions
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childBALife run)) (appendTransitions leaf4 leaf5)) = reachedBA45 run step5
    exact = sym (trans (appendTransitionsAssociative (priorReturnedBA run) leaf4 leaf5)
      (appendTransitionsAssociative base
        (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childBALife run)) (appendTransitions leaf4 leaf5)))
    0 noLate : NoLifecycleBy 3 (appendTransitions leaf4 leaf5)
    noLate = appendNoActorLife
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 3
        (outsideOne 3 4 (\eq => case eq of Refl impossible)) (reachedLeaf (root4Appended run)))
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 3
        (outsideOne 3 5 (\eq => case eq of Refl impossible)) (reachedLeaf (root5InRoot45 step5)))

||| Root4 follows the real Child3 block, without incorporating it into its
||| own body. The checked Root4 frame gives its installed Finish cell.
export
0 reachedRoot4Block : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 4 (reachedBA45 run step5)
reachedRoot4Block run step5 = reframePhysicalBlock
  (positionSingletonLeaf (fst fixtureDictionaries) (snd fixtureDictionaries) 4 (priorReturnedBA run)
    (reachedLeaf (root4Appended run)) leaf5 noEarly noLate
    (snd (activeInstalledAtFromCell (fst fixtureDictionaries) 4 (afterReachedLeaf (root4Appended run))
      (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Active id EmptyView))
      (root4CheckedActive (reachedRoot4Frame run)) Refl))
    (fst (root45RosterActivity _ (reachedRoot45Cells run step5) 4 (There (There Here)))))
  (sym (appendTransitionsAssociative (priorReturnedBA run) leaf4 leaf5))
  where
    0 leaf4 : Transitions (childBAEnd run) (afterReachedLeaf (root4Appended run))
    leaf4 = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run))
    0 leaf5 : Transitions (afterReachedLeaf (root4Appended run)) (afterReachedLeaf (root5InRoot45 step5))
    leaf5 = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root5InRoot45 step5))
    0 noEarly : NoLifecycleBy 4 (priorReturnedBA run)
    noEarly = appendNoActorLife (noEarlyAtRelease run 4 (\eq => case eq of Refl impossible))
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 4
        (outsideOne 4 3 (\eq => case eq of Refl impossible)) (childBALife run))
    0 noLate : NoLifecycleBy 4 leaf5
    noLate = noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 4
      (outsideOne 4 5 (\eq => case eq of Refl impossible)) (reachedLeaf (root5InRoot45 step5))

||| This singleton ends at the actual returned BA endpoint, not an
||| expected Root5 result. Its later trace is genuinely empty.
export
0 reachedRoot5Block : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (reachedBA45 run step5)
reachedRoot5Block run step5 = reframePhysicalBlock
  (positionSingletonLeaf (fst fixtureDictionaries) (snd fixtureDictionaries) 5 past (reachedLeaf (root5InRoot45 step5))
    NoTransitions noEarly NoLifecycleByEnd
    (snd (root45RosterActivity _ (reachedRoot45Cells run step5) 5 (There (There (There Here)))))
    (fst (root45RosterActivity _ (reachedRoot45Cells run step5) 5 (There (There (There Here))))))
  (cong (appendTransitions past) (rightIdentity (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
    (reachedLeaf (root5InRoot45 step5)))))
  where
    0 past : Transitions (siblingState 0) (afterReachedLeaf (root4Appended run))
    past = appendTransitions (priorReturnedBA run)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run)))
    0 noEarly : NoLifecycleBy 5 past
    noEarly = appendNoActorLife
      (appendNoActorLife (noEarlyAtRelease run 5 (\eq => case eq of Refl impossible))
        (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 5
          (outsideOne 5 3 (\eq => case eq of Refl impossible)) (childBALife run)))
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 5
        (outsideOne 5 4 (\eq => case eq of Refl impossible)) (reachedLeaf (root4Appended run)))
    0 rightIdentity : {0 x, y : SystemState Nat Bool (\key => Unit) Unit String} ->
      (trail : Transitions x y) -> appendTransitions trail NoTransitions = trail
    rightIdentity NoTransitions = Refl
    rightIdentity (MoreTransitions edge rest) = cong (MoreTransitions edge) (rightIdentity rest)

||| No lifecycle actor is inferred from a word alone. The prefix edges,
||| returned release route, Child3 and two actual root lifespines each
||| provide their own native coverage, combined at their observed cuts.
export
0 reachedCoverage45 : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) -> LifecycleActorsCovered [0,3,4,5] (reachedBA45 run step5)
reachedCoverage45 run step5 = appendNativeCoverage (appendNativeCoverage (appendNativeCoverage
  (appendNativeCoverage (siblingPrefixCovered Here) (releaseRouteCovered [0,3,4,5] (routeBAPrior run)))
  (singletonLeafCovered (fst fixtureDictionaries) (snd fixtureDictionaries) (There Here) (childBALife run)))
  (singletonLeafCovered (fst fixtureDictionaries) (snd fixtureDictionaries) (There (There Here)) (reachedLeaf (root4Appended run))))
  (singletonLeafCovered (fst fixtureDictionaries) (snd fixtureDictionaries) (There (There (There Here))) (reachedLeaf (root5InRoot45 step5)))

||| Dependent cut of the physical prefix before the opening.
0 windowStartCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {0 first, end : SystemState name key value world error} -> {0 whole : Transitions first end} ->
  (old : LocatedOpenEpisodeBlock name key world error value ne ke actor whole) ->
  (start : SystemState name key value world error ** Transitions first start)
windowStartCut old = (blockPreStart old ** traceBeforeBlock old)

||| Dependent cut of the physical prefix through Begin and the whole body.
0 windowThroughCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {0 first, end : SystemState name key value world error} -> {0 whole : Transitions first end} ->
  (old : LocatedOpenEpisodeBlock name key world error value ne ke actor whole) ->
  (endBody : SystemState name key value world error ** Transitions first endBody)
windowThroughCut old = (blockEnd old ** appendTransitions (traceBeforeBlock old)
  (MoreTransitions (beginTransition (blockOpening old)) (blockBody old)))

||| A physical singleton window reads back its real prefix before Begin
||| and the same prefix followed by both actual life edges.
0 singletonWindowReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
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
singletonWindowReadback ne ke _ past (LeafLifeThen _ _ _ LeafLifeDone) future noEarly noLate finishInstalled finalActive exact = (Refl, Refl)

||| An actual, chosen extension between two dependent trace prefixes.
0 TracePrefixGrowth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first : SystemState name key value world error} ->
  (old : (cut : SystemState name key value world error ** Transitions first cut)) ->
  (next : (cut : SystemState name key value world error ** Transitions first cut)) -> Type
TracePrefixGrowth (lo ** short) (hi ** longer) = (gap : Transitions lo hi ** longer = appendTransitions short gap)

||| Order the actual located blocks by a real intervening trace, not
||| by ordinals attached only to their actor names.
0 blockBeforeFromGap : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {lo, hi : name} ->
  {0 first, end : SystemState name key value world error} -> {0 whole : Transitions first end} ->
  (old : LocatedOpenEpisodeBlock name key world error value ne ke lo whole) ->
  (next : LocatedOpenEpisodeBlock name key world error value ne ke hi whole) ->
  (0 path : TracePrefixGrowth (windowThroughCut old) (windowStartCut next)) ->
  BlockBefore name key world error value ne ke whole lo hi old next
blockBeforeFromGap old next (gap ** stem) = MkBlockBefore gap
  (trans (cong (\past => appendTransitions past opening) stem)
    (appendTransitionsAssociative completedPast gap opening))
  where
    0 completedPast : Transitions first (blockEnd old)
    completedPast = appendTransitions (traceBeforeBlock old) (MoreTransitions (beginTransition (blockOpening old)) (blockBody old))
    0 opening : Transitions (blockPreStart next) (blockStart next)
    opening = MoreTransitions (beginTransition (blockOpening next)) NoTransitions

||| Child3's prefix stops at the returned release and its through-cut is
||| the exact priorReturnedBA, including its real Begin and Finish.
0 child3Cuts : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  (windowStartCut (reachedChild3Block run step5) = (routeBAPriorCut run ** appendTransitions siblingPrefix (releaseRouteTrace (routeBAPrior run))),
   windowThroughCut (reachedChild3Block run step5) = (childBAEnd run ** priorReturnedBA run))
child3Cuts run step5 = singletonWindowReadback (fst fixtureDictionaries) (snd fixtureDictionaries) 3
  (appendTransitions siblingPrefix (releaseRouteTrace (routeBAPrior run))) (childBALife run)
  (appendTransitions (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run)))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root5InRoot45 step5)))) noEarly noLate installedChild activeChild exact
  where
    0 base : Transitions (siblingState 0) (routeBAPriorCut run)
    base = appendTransitions siblingPrefix (releaseRouteTrace (routeBAPrior run))
    0 leaf4 : Transitions (childBAEnd run) (afterReachedLeaf (root4Appended run))
    leaf4 = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run))
    0 leaf5 : Transitions (afterReachedLeaf (root4Appended run)) (afterReachedLeaf (root5InRoot45 step5))
    leaf5 = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root5InRoot45 step5))
    0 exact : appendTransitions base (appendTransitions
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childBALife run)) (appendTransitions leaf4 leaf5)) = reachedBA45 run step5
    exact = sym (trans (appendTransitionsAssociative (priorReturnedBA run) leaf4 leaf5)
      (appendTransitionsAssociative base
        (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childBALife run)) (appendTransitions leaf4 leaf5)))
    0 noLate : NoLifecycleBy 3 (appendTransitions leaf4 leaf5)
    noLate = appendNoActorLife
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 3
        (outsideOne 3 4 (\eq => case eq of Refl impossible)) (reachedLeaf (root4Appended run)))
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 3
        (outsideOne 3 5 (\eq => case eq of Refl impossible)) (reachedLeaf (root5InRoot45 step5)))
    0 noEarly : NoLifecycleBy 3 base
    noEarly = noEarlyAtRelease run 3 (\eq => case eq of Refl impossible)
    0 installedChild : installedAt @{fst fixtureDictionaries} 3 (childBAEnd run) = True
    installedChild = snd (activeInstalledAtFromCell (fst fixtureDictionaries) 3 (childBAEnd run)
      (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
      (finishedChildCell (actualFinishedRegistry (root4PriorPlacement run))) Refl)
    0 activeChild : supportedActiveAt @{fst fixtureDictionaries} 3 (afterReachedLeaf (root5InRoot45 step5)) = True
    activeChild = fst (root45RosterActivity _ (reachedRoot45Cells run step5) 3 (There Here))

||| Root4's own start and through windows come from the same parsed leaf
||| append used in the BA trajectory.
0 root4Cuts : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  (windowStartCut (reachedRoot4Block run step5) = (childBAEnd run ** priorReturnedBA run),
   windowThroughCut (reachedRoot4Block run step5) = (afterReachedLeaf (root4Appended run) ** appendTransitions (priorReturnedBA run)
     (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run)))))
root4Cuts run step5 = singletonWindowReadback (fst fixtureDictionaries) (snd fixtureDictionaries) 4
  (priorReturnedBA run) (reachedLeaf (root4Appended run)) leaf5 noEarly noLate installed4 active4
  (sym (appendTransitionsAssociative (priorReturnedBA run) leaf4 leaf5))
  where
    0 leaf4 : Transitions (childBAEnd run) (afterReachedLeaf (root4Appended run))
    leaf4 = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run))
    0 leaf5 : Transitions (afterReachedLeaf (root4Appended run)) (afterReachedLeaf (root5InRoot45 step5))
    leaf5 = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root5InRoot45 step5))
    0 noEarly : NoLifecycleBy 4 (priorReturnedBA run)
    noEarly = appendNoActorLife (noEarlyAtRelease run 4 (\eq => case eq of Refl impossible))
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 4
        (outsideOne 4 3 (\eq => case eq of Refl impossible)) (childBALife run))
    0 noLate : NoLifecycleBy 4 leaf5
    noLate = noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 4
      (outsideOne 4 5 (\eq => case eq of Refl impossible)) (reachedLeaf (root5InRoot45 step5))
    0 installed4 : installedAt @{fst fixtureDictionaries} 4 (afterReachedLeaf (root4Appended run)) = True
    installed4 = snd (activeInstalledAtFromCell (fst fixtureDictionaries) 4 (afterReachedLeaf (root4Appended run))
      (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Active id EmptyView))
      (root4CheckedActive (reachedRoot4Frame run)) Refl)
    0 active4 : supportedActiveAt @{fst fixtureDictionaries} 4 (afterReachedLeaf (root5InRoot45 step5)) = True
    active4 = fst (root45RosterActivity _ (reachedRoot45Cells run step5) 4 (There (There Here)))

||| Root5's through-cut is the exact final BA run, following the two
||| earlier singleton lifecycles at the real opening cut.
0 root5Cuts : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  (windowStartCut (reachedRoot5Block run step5) = (afterReachedLeaf (root4Appended run) ** appendTransitions (priorReturnedBA run)
     (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run)))),
   windowThroughCut (reachedRoot5Block run step5) = (afterReachedLeaf (root5InRoot45 step5) ** reachedBA45 run step5))
root5Cuts run step5 = singletonWindowReadback (fst fixtureDictionaries) (snd fixtureDictionaries) 5
  past (reachedLeaf (root5InRoot45 step5)) NoTransitions noEarly NoLifecycleByEnd
  (snd (root45RosterActivity _ (reachedRoot45Cells run step5) 5 (There (There (There Here)))))
  (fst (root45RosterActivity _ (reachedRoot45Cells run step5) 5 (There (There (There Here)))))
  (cong (appendTransitions past) (rightIdentity (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
    (reachedLeaf (root5InRoot45 step5)))))
  where
    0 past : Transitions (siblingState 0) (afterReachedLeaf (root4Appended run))
    past = appendTransitions (priorReturnedBA run)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run)))
    0 noEarly : NoLifecycleBy 5 past
    noEarly = appendNoActorLife
      (appendNoActorLife (noEarlyAtRelease run 5 (\eq => case eq of Refl impossible))
        (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 5
          (outsideOne 5 3 (\eq => case eq of Refl impossible)) (childBALife run)))
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 5
        (outsideOne 5 4 (\eq => case eq of Refl impossible)) (reachedLeaf (root4Appended run)))
    0 rightIdentity : {0 x, y : SystemState Nat Bool (\key => Unit) Unit String} ->
      (trail : Transitions x y) -> appendTransitions trail NoTransitions = trail
    rightIdentity NoTransitions = Refl
    rightIdentity (MoreTransitions edge rest) = cong (MoreTransitions edge) (rightIdentity rest)

||| At the actual routed boundary the missing part of the parent's
||| prefix-through-body is exactly its old post-window trace.
0 parentThroughRelease : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) -> TracePrefixGrowth (windowThroughCut (reachedParent0Block run step5))
    (routeBAPriorCut run ** appendTransitions siblingPrefix (releaseRouteTrace (routeBAPrior run)))
parentThroughRelease run step5 = fromDecomposition (parentBlockAtRelease run)
  where
    0 fromDecomposition : {0 cut : SystemState Nat Bool (\key => Unit) Unit String} ->
      {0 stem : Transitions (siblingState 0) cut} ->
      (block : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 stem) ->
      TracePrefixGrowth (windowThroughCut block) (cut ** stem)
    fromDecomposition block = (traceAfterBlock block **
      trans (sym (blockDecomposition block)) (sym (appendTransitionsAssociative (traceBeforeBlock block)
        (MoreTransitions (beginTransition (blockOpening block)) (blockBody block)) (traceAfterBlock block))))

||| Extend the chosen physical gap by another checked segment. The proof
||| retains that very segment even when the actor pair is nonadjacent.
0 growPhysicalGap : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, cut, end : SystemState name key value world error} ->
  (old : (oldEnd : SystemState name key value world error ** Transitions first oldEnd)) ->
  (past : Transitions first cut) -> (extra : Transitions cut end) ->
  (0 before : TracePrefixGrowth old (cut ** past)) ->
  TracePrefixGrowth old (end ** appendTransitions past extra)
growPhysicalGap (_ ** old) past extra (gap ** stem) = (appendTransitions gap extra **
  trans (cong (\segment => appendTransitions segment extra) stem) (appendTransitionsAssociative old gap extra))

||| Replace only the propositions identifying dependent prefixes, keeping
||| the chosen physical path of the original growth proof.
0 readBackPhysicalGap : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first : SystemState name key value world error} ->
  {0 startSeen, endSeen, startNative, endNative : (cut : SystemState name key value world error ** Transitions first cut)} ->
  (0 sameStart : startSeen = startNative) -> (0 sameEnd : endSeen = endNative) ->
  (0 gap : TracePrefixGrowth startNative endNative) -> TracePrefixGrowth startSeen endSeen
readBackPhysicalGap Refl Refl gap = gap

||| At one shared physical cut, zero extra edges is a genuine gap.
0 zeroPhysicalGap : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first : SystemState name key value world error} ->
  (observed : (cut : SystemState name key value world error ** Transitions first cut)) -> TracePrefixGrowth observed observed
zeroPhysicalGap (_ ** past) = (NoTransitions ** sym (rightId past))
  where
    0 rightId : {0 a, b : SystemState name key value world error} ->
      (run : Transitions a b) -> appendTransitions run NoTransitions = run
    rightId NoTransitions = Refl
    rightId (MoreTransitions edge rest) = cong (MoreTransitions edge) (rightId rest)

||| Actor 3 precedes 4 through the actual intervening native segment.
0 child3BeforeRoot4 : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedBA45 run step5) 3 4
    (reachedChild3Block run step5) (reachedRoot4Block run step5)
child3BeforeRoot4 run step5 = blockBeforeFromGap (reachedChild3Block run step5) (reachedRoot4Block run step5)
  (readBackPhysicalGap (snd (child3Cuts run step5)) (fst (root4Cuts run step5))
    (zeroPhysicalGap (childBAEnd run ** priorReturnedBA run)))

||| Actor 3 precedes 5 through the actual intervening native segment.
0 child3BeforeRoot5 : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedBA45 run step5) 3 5
    (reachedChild3Block run step5) (reachedRoot5Block run step5)
child3BeforeRoot5 run step5 = blockBeforeFromGap (reachedChild3Block run step5) (reachedRoot5Block run step5)
  (readBackPhysicalGap (snd (child3Cuts run step5)) (fst (root5Cuts run step5))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run)) ** Refl))

||| Actor 4 precedes 5 through the actual intervening native segment.
0 root4BeforeRoot5 : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedBA45 run step5) 4 5
    (reachedRoot4Block run step5) (reachedRoot5Block run step5)
root4BeforeRoot5 run step5 = blockBeforeFromGap (reachedRoot4Block run step5) (reachedRoot5Block run step5)
  (readBackPhysicalGap (snd (root4Cuts run step5)) (fst (root5Cuts run step5))
    (zeroPhysicalGap (afterReachedLeaf (root4Appended run) ** appendTransitions (priorReturnedBA run)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run))))))

||| Actor 0 precedes 3 through the actual intervening native segment.
0 parentBeforeChild3 : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedBA45 run step5) 0 3
    (reachedParent0Block run step5) (reachedChild3Block run step5)
parentBeforeChild3 run step5 = blockBeforeFromGap (reachedParent0Block run step5) (reachedChild3Block run step5)
  (readBackPhysicalGap {startSeen = windowThroughCut (reachedParent0Block run step5)}
    {startNative = windowThroughCut (reachedParent0Block run step5)} Refl (fst (child3Cuts run step5)) (parentThroughRelease run step5))

||| Actor 0 precedes 4 through the actual intervening native segment.
0 parentBeforeRoot4 : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedBA45 run step5) 0 4
    (reachedParent0Block run step5) (reachedRoot4Block run step5)
parentBeforeRoot4 run step5 = blockBeforeFromGap (reachedParent0Block run step5) (reachedRoot4Block run step5)
  (readBackPhysicalGap {startSeen = windowThroughCut (reachedParent0Block run step5)}
    {startNative = windowThroughCut (reachedParent0Block run step5)} Refl (fst (root4Cuts run step5))
    (growPhysicalGap (windowThroughCut (reachedParent0Block run step5))
      (appendTransitions siblingPrefix (releaseRouteTrace (routeBAPrior run)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childBALife run)) (parentThroughRelease run step5)))

||| Actor 0 precedes 5 through the actual intervening native segment.
0 parentBeforeRoot5 : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedBA45 run step5) 0 5
    (reachedParent0Block run step5) (reachedRoot5Block run step5)
parentBeforeRoot5 run step5 = blockBeforeFromGap (reachedParent0Block run step5) (reachedRoot5Block run step5)
  (readBackPhysicalGap {startSeen = windowThroughCut (reachedParent0Block run step5)}
    {startNative = windowThroughCut (reachedParent0Block run step5)} Refl (fst (root5Cuts run step5))
    (growPhysicalGap (windowThroughCut (reachedParent0Block run step5)) (priorReturnedBA run)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run)))
      (growPhysicalGap (windowThroughCut (reachedParent0Block run step5))
        (appendTransitions siblingPrefix (releaseRouteTrace (routeBAPrior run)))
        (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childBALife run)) (parentThroughRelease run step5))))

||| Select a real obtained native block by the position in the actual
||| support linearization. No search for a different matching actor word.
export
0 reachedBlockFromOrder : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) -> (n : Nat) -> Elem n [0,3,4,5] ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) n (reachedBA45 run step5)
reachedBlockFromOrder run step5 n pos = choose [0,3,4,5]
  (reachedParent0Block run step5, (reachedChild3Block run step5, (reachedRoot4Block run step5, (reachedRoot5Block run step5, ())))) pos
  where
    0 BlockAt : Nat -> Type
    BlockAt a = LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) a (reachedBA45 run step5)
    0 BlocksAt : List Nat -> Type
    BlocksAt [] = Unit
    BlocksAt (a :: rest) = (BlockAt a, BlocksAt rest)
    0 choose : (order : List Nat) -> BlocksAt order -> Elem n order -> BlockAt n
    choose [] _ absent = absurd absent
    choose (_ :: _) (here, _) Here = here
    choose (_ :: rest) (_, next) (There later) = choose rest next later

||| An arbitrary ordered positional table: Left stores one dependent row;
||| Right stores all rows. Tail inclusions are part of the indexing, so
||| recursive order lookup never inverts Nat literals or searches names.
public export
data PositionalTable : {a : Type} -> (names : List a) ->
  Either ((x : a) -> Elem x names -> Type)
    ((x, y : a) -> Elem x names -> Elem y names -> Type) -> Type where
  EmptyPositionRow : {a : Type} -> {0 row : (x : a) -> Elem x [] -> Type} -> PositionalTable [] (Left row)
  ExtendPositionRow : {a : Type} -> {0 names : List a} -> {0 x : a} ->
    {0 row : (y : a) -> Elem y (x :: names) -> Type} ->
    row x Here -> PositionalTable names (Left (\y, p => row y (There p))) -> PositionalTable (x :: names) (Left row)
  EmptyPositionMatrix : {a : Type} -> {0 table : (x, y : a) -> Elem x [] -> Elem y [] -> Type} -> PositionalTable [] (Right table)
  ExtendPositionMatrix : {a : Type} -> {0 names : List a} -> {0 x : a} ->
    {0 table : (y, z : a) -> Elem y (x :: names) -> Elem z (x :: names) -> Type} ->
    PositionalTable names (Left (\y, p => table x y Here (There p))) ->
    PositionalTable names (Right (\y, z, p, q => table y z (There p) (There q))) ->
    PositionalTable (x :: names) (Right table)

||| Eliminate an arbitrary positional matrix. BeforeIn drives the walk;
||| code does not enumerate actor literals, choose gaps or compare states.
export
0 orderedFromPositionalTable : {a : Type} -> {0 names : List a} ->
  {0 family : (x,y : a) -> Elem x names -> Elem y names -> Type} ->
  (0 unique : UniqueKeys names) -> (0 matrix : PositionalTable names (Right family)) ->
  (x, y : a) -> (p : Elem x names) -> (q : Elem y names) -> BeforeIn x y names -> family x y p q
orderedFromPositionalTable unique matrix x y p q walk = case ascend matrix walk of
  (thereP ** thereQ ** selected) => rewrite samePosition unique p thereP in
    rewrite samePosition unique q thereQ in selected
  where
    0 samePosition : {0 n : a} -> {0 roster : List a} -> UniqueKeys roster -> (p, q : Elem n roster) -> p = q
    samePosition UniqueNil p q = absurd p
    samePosition (UniqueCons apart rest) Here Here = Refl
    samePosition (UniqueCons apart rest) Here (There q) = absurd (apart q)
    samePosition (UniqueCons apart rest) (There p) Here = absurd (apart p)
    samePosition (UniqueCons apart rest) (There p) (There q) = cong There (samePosition rest p q)
    0 rowAt : {0 roster : List a} -> {0 cells : (n : a) -> Elem n roster -> Type} ->
      {0 n : a} -> PositionalTable roster (Left cells) -> (p : Elem n roster) -> cells n p
    rowAt EmptyPositionRow absent = absurd absent
    rowAt (ExtendPositionRow top _) Here = top
    rowAt (ExtendPositionRow _ rest) (There p) = rowAt rest p
    0 ascend : {0 roster : List a} -> {0 cells : (l,h : a) -> Elem l roster -> Elem h roster -> Type} ->
      {0 l,h : a} -> PositionalTable roster (Right cells) -> BeforeIn l h roster ->
      (p : Elem l roster ** q : Elem h roster ** cells l h p q)
    ascend EmptyPositionMatrix absent impossible
    ascend (ExtendPositionMatrix row _) (BeforeHere p) = (Here ** There p ** rowAt row p)
    ascend (ExtendPositionMatrix _ rest) (BeforeThere inner) = case ascend rest inner of
      (posL ** posR ** found) => (There posL ** There posR ** found)

||| Populate every row from this one produced run. In particular the
||| nonadjacent pairs retain the physically intervening checked packets.
export
0 reachedPositionMatrix : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  PositionalTable [0,3,4,5] (Right (\l, h, p, q =>
    BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (reachedBA45 run step5) l h (reachedBlockFromOrder run step5 l p) (reachedBlockFromOrder run step5 h q)))
reachedPositionMatrix run step5 = ExtendPositionMatrix
  (ExtendPositionRow (parentBeforeChild3 run step5) (ExtendPositionRow (parentBeforeRoot4 run step5)
    (ExtendPositionRow (parentBeforeRoot5 run step5) EmptyPositionRow)))
  (ExtendPositionMatrix (ExtendPositionRow (child3BeforeRoot4 run step5)
      (ExtendPositionRow (child3BeforeRoot5 run step5) EmptyPositionRow))
    (ExtendPositionMatrix (ExtendPositionRow (root4BeforeRoot5 run step5) EmptyPositionRow)
      (ExtendPositionMatrix EmptyPositionRow EmptyPositionMatrix)))
