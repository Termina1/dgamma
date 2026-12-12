module DGamma.L2R51EmptyFinish

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Core
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike

%default total
%unbound_implicits off

||| Use the actual lookup at the pre-Finish cut. LFinishTag alone
||| cannot rule out a stage: a nonempty iterator may yield that tag.
||| Here no nonempty iterator suffix is reachable from Reloading [].
export
0 noStageAtEmptyFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (parent : Parent name) -> (provisions : CoeffectSpec key) ->
  (before, after : SystemState name key value world error) ->
  (0 checked : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (LAdvance actor) before = Just (LFinishTag, after)) ->
  (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry before) =
    Just (setFiberLifecycle (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent) (Reloading [] id EmptyView))) ->
  (selected : name) -> IteratorStage name key world error value selected
    (MoreTransitions (Fired {before} {afterState = after} ne ke (LAdvance actor) LFinishTag checked) NoTransitions) -> Void
noStageAtEmptyFinish {name} {key} {world} {error} {value} ne ke actor parent provisions before after checked found selected
    (StageFromAdvance {before = at} {afterState = next} n k _ tag eq present fiber seen remaining acc view life step rest reach) =
  atOrigin (Fired {before = at} {afterState = next} n k (LAdvance selected) tag eq) present fiber seen remaining acc view life step rest reach
  where
    0 model : Fiber name key value world error
    model = setFiberLifecycle (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent) (Reloading [] id EmptyView)
    0 impossibleEmpty : {0 item : Type} -> {0 step : item} -> {0 tail : List item} -> ReachableSuffix [] (step :: tail) -> Void
    impossibleEmpty reach impossible
    0 Steps : Fiber name key value world error -> Type
    Steps f = StepEffect key value world error (dependencies (componentDependencies (fiberComponent f))) (componentProvisions (fiberComponent f))
    0 Accum : Fiber name key value world error -> Type
    Accum f = LocalState key value world (componentProvisions (fiberComponent f)) -> LocalState key value world (componentProvisions (fiberComponent f))
    0 CoView : Fiber name key value world error -> Type
    CoView f = View name (dependencies (componentDependencies (fiberComponent f)))
    0 rejectSuffix : (remaining : List (Steps model)) -> (acc : Accum model) -> (view : CoView model) ->
      fiberLifecycle model = Reloading remaining acc view -> (step : Steps model) -> (rest : List (Steps model)) ->
      ReachableSuffix remaining (step :: rest) -> Void
    rejectSuffix [] _ _ _ _ _ reached = impossibleEmpty reached
    rejectSuffix (_ :: _) acc view life _ _ reached = case life of Refl impossible
    0 NoNonemptySuffix : Fiber name key value world error -> Type
    NoNonemptySuffix fiber = (remaining : List (Steps fiber)) -> (acc : Accum fiber) -> (view : CoView fiber) ->
      fiberLifecycle fiber = Reloading remaining acc view -> (step : Steps fiber) -> (rest : List (Steps fiber)) ->
      ReachableSuffix remaining (step :: rest) -> Void
    0 rejectFiber : (fiber : Fiber name key value world error) -> (0 same : model = fiber) -> NoNonemptySuffix fiber
    rejectFiber fiber same = replace {p = NoNonemptySuffix} same rejectSuffix
    0 StageObstruction : {0 s, t : SystemState name key value world error} -> Transition s t -> Type
    StageObstruction {s} (Fired stageNe _ (LAdvance who) _ _) =
      (fiber : Fiber name key value world error) -> lookupFiber {name} {key} {world} {error} {value} @{stageNe} who (registry s) = Just fiber ->
      (remaining : List (Steps fiber)) -> (acc : Accum fiber) -> (view : CoView fiber) ->
      fiberLifecycle fiber = Reloading remaining acc view -> (step : Steps fiber) -> (rest : List (Steps fiber)) ->
      ReachableSuffix remaining (step :: rest) -> Void
    StageObstruction _ = Unit
    0 atOrigin : {0 s, t : SystemState name key value world error} -> (edge : Transition s t) ->
      OccursIn edge (MoreTransitions (Fired {before} {afterState = after} ne ke (LAdvance actor) LFinishTag checked) NoTransitions) -> StageObstruction edge
    atOrigin _ OccursHere = \fiber, seen => rejectFiber fiber (justInjective (trans (sym found) seen))
    atOrigin _ (OccursLater missing) = void (noOccurrenceInEmpty missing)

||| Both actual Finish forward generators are identity on arbitrary
||| related effect inputs. Stage absence is the lookup-derived fact above,
||| not a claim that there is no ActualForwardGenerator for Finish.
export
0 emptyFinishReplay : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (parent : Parent name) -> (provisions : CoeffectSpec key) ->
  (beginL, endL, beginR, endR : SystemState name key value world error) ->
  (0 lChecked : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (LAdvance actor) beginL = Just (LFinishTag, endL)) ->
  (0 rChecked : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (LAdvance actor) beginR = Just (LFinishTag, endR)) ->
  (0 lCell : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry beginL) =
    Just (setFiberLifecycle (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent) (Reloading [] id EmptyView))) ->
  (0 rCell : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry beginR) =
    Just (setFiberLifecycle (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent) (Reloading [] id EmptyView))) ->
  RelationalReplayCorrespondence name key world error value
    (MoreTransitions (Fired {before = beginL} {afterState = endL} ne ke (LAdvance actor) LFinishTag lChecked) NoTransitions)
    (MoreTransitions (Fired {before = beginR} {afterState = endR} ne ke (LAdvance actor) LFinishTag rChecked) NoTransitions)
emptyFinishReplay {name} {key} {world} {error} {value} ne ke actor parent provisions beginL endL beginR endR lChecked rChecked lCell rCell =
  singletonAdvanceRAR ne ke actor LFinishTag beginL endL beginR endR lChecked rChecked
    (MkSingletonAdvanceStageReplayFamily (\selected, stage =>
      void (noStageAtEmptyFinish ne ke actor parent provisions beginR endR rChecked rCell selected stage)))
    related
  where
    0 exact : (start : SystemState name key value world error) ->
      (0 atCell : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry start) =
        Just (setFiberLifecycle (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent) (Reloading [] id EmptyView))) ->
      (input : EffectState name key value world) -> partialEffectMapFor ne ke (LAdvance actor) LFinishTag start input = Just input
    exact start atCell input = rewrite atCell in Refl
    0 related : PartialMapsRelated (EffectStateEquivalence ke)
      (partialEffectMapFor ne ke (LAdvance actor) LFinishTag beginL)
      (partialEffectMapFor ne ke (LAdvance actor) LFinishTag beginR)
    related {x} {y} inputs = rewrite exact beginL lCell x in rewrite exact beginR rCell y in PartialDefined inputs
