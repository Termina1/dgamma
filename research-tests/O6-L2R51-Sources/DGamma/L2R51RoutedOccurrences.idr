module DGamma.L2R51RoutedOccurrences

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Core
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R51ForwardOccurrences
import DGamma.L2R51RootReplay

%default total
%unbound_implicits off

||| Produce correspondence for actual routed controls AND their ordered
||| root suffix, indexed by both original release spines. Locate removals
||| by consuming OccursIn itself: target head goes to source second,
||| target second goes to source head. No matching by scalar name alone.
export
0 routedControlAndRootReplay : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (ambient : world) ->
  (rows : Registry name key value world error) -> (a, b : name) ->
  {roots : List (name, Component key value world error)} ->
  {endL, endR : SystemState name key value world error} ->
  (left : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient rows [a,b] roots endL) ->
  (right : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient rows [b,a] roots endR) ->
  RelationalReplayCorrespondence name key world error value (releaseRouteTrace left) (releaseRouteTrace right)
routedControlAndRootReplay {name} {key} {world} {error} {value} ne ke ambient rows a b
    (ReleaseStep _ ab1 (ReleaseStep _ ab2 (ReleasesDone rootsL)))
    (ReleaseStep _ ba1 (ReleaseStep _ ba2 (ReleasesDone rootsR))) =
  r97AppendRelationalReplayCorrespondence originalPair (rootRouteTrace rootsL) returnedPair (rootRouteTrace rootsR)
    (forwardOccurrenceReplay {source = originalPair} {target = returnedPair} locate noStage)
    (orderedRootReplay ne ke rootsL rootsR)
  where
    0 start : SystemState name key value world error
    start = MkSystemState ambient rows
    0 left1 : SystemState name key value world error
    left1 = MkSystemState ambient (deleteBinding @{ne} a rows)
    0 left2 : SystemState name key value world error
    left2 = MkSystemState ambient (deleteBinding @{ne} b (deleteBinding @{ne} a rows))
    0 right1 : SystemState name key value world error
    right1 = MkSystemState ambient (deleteBinding @{ne} b rows)
    0 right2 : SystemState name key value world error
    right2 = MkSystemState ambient (deleteBinding @{ne} a (deleteBinding @{ne} b rows))
    0 originalPair : Transitions start left2
    originalPair = MoreTransitions (Fired {before = start} {afterState = left1} ne ke (ORemove a) ORemoveTag ab1)
      (MoreTransitions (Fired {before = left1} {afterState = left2} ne ke (ORemove b) ORemoveTag ab2) NoTransitions)
    0 returnedPair : Transitions start right2
    returnedPair = MoreTransitions (Fired {before = start} {afterState = right1} ne ke (ORemove b) ORemoveTag ba1)
      (MoreTransitions (Fired {before = right1} {afterState = right2} ne ke (ORemove a) ORemoveTag ba2) NoTransitions)
    0 locate : {0 x, y : SystemState name key value world error} -> (step : Transition x y) ->
      OccursIn step returnedPair -> ForwardOccurrenceReplay name key world error value originalPair step
    locate _ OccursHere = MkForwardOccurrenceReplay left1 left2 ne ke (ORemove b) ORemoveTag ab2
      (OccursLater OccursHere) Refl Refl
      (\observed, inputs => partialEffectMapForRespects ne observed (ORemove b) ORemoveTag left1 _ _ inputs)
    locate _ (OccursLater OccursHere) = MkForwardOccurrenceReplay start left1 ne ke (ORemove a) ORemoveTag ab1
      OccursHere Refl Refl
      (\observed, inputs => partialEffectMapForRespects ne observed (ORemove a) ORemoveTag start _ _ inputs)
    locate _ (OccursLater (OccursLater missing)) = void (noOccurrenceInEmpty missing)
    0 excludesAdvance : {0 x, y : SystemState name key value world error} -> (step : Transition x y) ->
      OccursIn step returnedPair -> (actor : name) -> transitionAction step = LAdvance actor -> Void
    excludesAdvance _ OccursHere actor same = case same of Refl impossible
    excludesAdvance _ (OccursLater OccursHere) actor same = case same of Refl impossible
    excludesAdvance _ (OccursLater (OccursLater missing)) actor same = noOccurrenceInEmpty missing
    0 noStage : (selected : name) -> IteratorStage name key world error value selected returnedPair -> Void
    noStage selected (StageFromAdvance n k _ tag eq present _ _ _ _ _ _ _ _ _) =
      excludesAdvance (Fired n k (LAdvance selected) tag eq) present selected Refl
