module DGamma.CP5ReachedProjectionSilence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5ReachedProjectionCopied
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedProjectionTape
import DGamma.CP5ReachedProjectionPlan
import DGamma.CP5TrivialAmbient
import DGamma.Metatheory
import DGamma.Unified
import Decidable.Equality

%default total
%unbound_implicits off

0 fiberAdvanceImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {l, r : Fiber name key value world error} -> RuntimeRowImage l r -> (probe : EffectState name key value world) ->
  fiberAdvanceRuntimeEffectMap ne ke actor l probe = fiberAdvanceRuntimeEffectMap ne ke actor r probe
fiberAdvanceImage {name} {key} {world} {error} {value} ne ke actor (SameRuntimeRow {component} {parent} {bit} {l} {r} {life} _) probe = read life
  where
    0 read : (phase : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)) ->
      fiberAdvanceRuntimeEffectMap ne ke actor (MkFiber component parent bit l phase) probe =
        fiberAdvanceRuntimeEffectMap ne ke actor (MkFiber component parent bit r phase) probe
    read (Inactive _) = Refl
    read (Active _ _) = Refl
    read (Unloading _ _ _) = Refl
    read (Reloading [] _ _) = Refl
    read (Reloading (step :: rest) acc view) =
      resolve (resolveEffectValues @{ke} (dependencies (componentDependencies component)) view probe) Refl
      where
        0 resolve : (result : Maybe (DepValues key value (dependencies (componentDependencies component)))) ->
          resolveEffectValues @{ke} (dependencies (componentDependencies component)) view probe = result ->
          fiberAdvanceRuntimeEffectMap ne ke actor (MkFiber component parent bit l (Reloading (step :: rest) acc view)) probe =
          fiberAdvanceRuntimeEffectMap ne ke actor (MkFiber component parent bit r (Reloading (step :: rest) acc view)) probe
        resolve Nothing observed = rewrite observed in Refl
        resolve (Just _) observed = rewrite observed in Refl

0 advanceLookupImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (before, projected : SystemState name key value world error) ->
  CopiedAdvanceInputs ne (LAdvance actor) before projected -> (probe : EffectState name key value world) ->
  advanceRuntimeEffectMap ne ke actor before probe = advanceRuntimeEffectMap ne ke actor projected probe
advanceLookupImage {name} {key} {world} {error} {value} ne ke actor before projected copied probe =
  observe (lookupFiber @{ne} actor (registry before)) (lookupFiber @{ne} actor (registry projected)) Refl Refl copied
  where
    0 observe : (l, r : Maybe (Fiber name key value world error)) ->
      lookupFiber @{ne} actor (registry before) = l -> lookupFiber @{ne} actor (registry projected) = r ->
      RuntimeLookupImage l r -> advanceRuntimeEffectMap ne ke actor before probe = advanceRuntimeEffectMap ne ke actor projected probe
    observe Nothing Nothing left right SameMissing = rewrite left in rewrite right in Refl
    observe (Just _) (Just _) left right (SamePresent image) = rewrite left in rewrite right in fiberAdvanceImage ne ke actor image probe

0 copiedRuleEffect :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (action : Action name key value world error) -> (tag : RuleTag) ->
  (before, projected : SystemState name key value world error) -> CopiedAdvanceInputs ne action before projected ->
  cursorSafeLabel action tag = True -> (probe : EffectState name key value world) ->
  partialEffectMapFor ne ke action tag before probe = partialEffectMapFor ne ke action tag projected probe
copiedRuleEffect _ _ (OInsert _ _ _) _ _ _ _ _ _ = Refl
copiedRuleEffect _ _ (ORetire _) _ _ _ _ _ _ = Refl
copiedRuleEffect _ _ (ORemove _) _ _ _ _ _ _ = Refl
copiedRuleEffect _ _ (LBegin _) _ _ _ _ _ _ = Refl
copiedRuleEffect _ _ (LDivert _) _ _ _ _ _ _ = Refl
copiedRuleEffect _ _ (LLeave _) _ _ _ _ _ _ = Refl
copiedRuleEffect _ _ (LUnload _) _ _ _ _ Refl _ impossible
copiedRuleEffect ne ke (LAdvance actor) LIterTag before projected copied _ probe = advanceLookupImage ne ke actor before projected copied probe
copiedRuleEffect ne ke (LAdvance actor) LFinishTag before projected copied _ probe = advanceLookupImage ne ke actor before projected copied probe
copiedRuleEffect ne ke (LAdvance actor) LDivertTag before projected copied _ probe = advanceLookupImage ne ke actor before projected copied probe
copiedRuleEffect _ _ (LAdvance _) OInsertTag _ _ _ _ _ = Refl
copiedRuleEffect _ _ (LAdvance _) ORetireTag _ _ _ _ _ = Refl
copiedRuleEffect _ _ (LAdvance _) ORemoveTag _ _ _ _ _ = Refl
copiedRuleEffect _ _ (LAdvance _) LBeginTag _ _ _ _ _ = Refl
copiedRuleEffect _ _ (LAdvance _) LRaiseTag _ _ _ _ _ = Refl
copiedRuleEffect _ _ (LAdvance _) LLeaveTag _ _ _ _ _ = Refl
copiedRuleEffect _ _ (LAdvance _) LUnloadTag _ _ _ _ _ = Refl

0 carryCopiedStage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {lStart, lEnd, before, afterState, projected : SystemState name key value world error} -> {original : Transitions lStart lEnd} ->
  (tag : RuleTag) -> (fires : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, afterState)) ->
  OccursIn (Fired {before} {afterState} ne ke (LAdvance actor) tag fires) original ->
  (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry projected) = Just cell ->
  CopiedAdvanceInputs ne (LAdvance actor) before projected ->
  (remaining : List (StepEffect key value world error (dependencies (componentDependencies (fiberComponent cell))) (componentProvisions (fiberComponent cell)))) ->
  (accum : LocalState key value world (componentProvisions (fiberComponent cell)) -> LocalState key value world (componentProvisions (fiberComponent cell))) ->
  (view : View name (dependencies (componentDependencies (fiberComponent cell)))) -> fiberLifecycle cell = Reloading remaining accum view ->
  (step : StepEffect key value world error (dependencies (componentDependencies (fiberComponent cell))) (componentProvisions (fiberComponent cell))) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies (fiberComponent cell))) (componentProvisions (fiberComponent cell)))) ->
  ReachableSuffix remaining (step :: rest) ->
  (prior : IteratorStage name key world error value actor original **
    ((probe : EffectState name key value world) -> iteratorStageEffect prior probe = iteratorStageEffectData ne ke actor cell view step rest probe))
carryCopiedStage {name} {key} {world} {error} {value} ne ke actor {before} {projected} {original} tag fires occurs cell found copied =
  read (lookupFiber @{ne} actor (registry before)) Refl cell (replace
    {p = \seen => RuntimeLookupImage (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry before)) seen} found copied)
  where
    0 read : (old : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry before) = old ->
      (matchingCell : Fiber name key value world error) -> RuntimeLookupImage old (Just matchingCell) ->
      (remaining : List (StepEffect key value world error (dependencies (componentDependencies (fiberComponent matchingCell))) (componentProvisions (fiberComponent matchingCell)))) ->
      (accum : LocalState key value world (componentProvisions (fiberComponent matchingCell)) -> LocalState key value world (componentProvisions (fiberComponent matchingCell))) ->
      (view : View name (dependencies (componentDependencies (fiberComponent matchingCell)))) -> fiberLifecycle matchingCell = Reloading remaining accum view ->
      (step : StepEffect key value world error (dependencies (componentDependencies (fiberComponent matchingCell))) (componentProvisions (fiberComponent matchingCell))) ->
      (rest : List (StepEffect key value world error (dependencies (componentDependencies (fiberComponent matchingCell))) (componentProvisions (fiberComponent matchingCell)))) ->
      ReachableSuffix remaining (step :: rest) ->
      (prior : IteratorStage name key world error value actor original **
        ((probe : EffectState name key value world) -> iteratorStageEffect prior probe = iteratorStageEffectData ne ke actor matchingCell view step rest probe))
    read _ atOld _ (SamePresent (SameRuntimeRow {component} {parent} {bit} {l} {r} {life} _)) remaining accum view actual step rest suffix =
      (StageFromAdvance ne ke actor tag fires occurs (MkFiber component parent bit l life) atOld
        remaining accum view actual step rest suffix ** sameStage)
      where
        0 sameStage : (probe : EffectState name key value world) ->
          iteratorStageEffectData ne ke actor (MkFiber component parent bit l life) view step rest probe =
          iteratorStageEffectData ne ke actor (MkFiber component parent bit r life) view step rest probe
        sameStage probe = compare (iteratorStageOutcomeData ne ke actor (MkFiber component parent bit l life) view step rest probe) Refl
          where

            0 compare : (seen : Maybe (IteratorStageOutcome name key value world error)) ->
              iteratorStageOutcomeData ne ke actor (MkFiber component parent bit l life) view step rest probe = seen ->
              iteratorStageEffectData ne ke actor (MkFiber component parent bit l life) view step rest probe =
              iteratorStageEffectData ne ke actor (MkFiber component parent bit r life) view step rest probe
            compare Nothing result = rewrite result in Refl
            compare (Just (IteratorRaised _)) result = rewrite result in Refl
            compare (Just (IteratorYielded _ _ _)) result = rewrite result in Refl

0 copiedIteratorStage :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {lStart, lEnd, rStart, rEnd : SystemState name key value world error} ->
  {original : Transitions lStart lEnd} -> {projected : Transitions rStart rEnd} ->
  CopiedReachedTape ne ke original projected -> (stage : IteratorStage name key world error value actor projected) ->
  (prior : IteratorStage name key world error value actor original **
    ((probe : EffectState name key value world) -> iteratorStageEffect prior probe = iteratorStageEffect stage probe))
copiedIteratorStage copied (StageFromAdvance ne ke actor tag checked occurs cell found remaining accum view life step rest suffix) =
  case copiedHeadOrigin copied (Fired ne ke (LAdvance actor) tag checked) occurs of
    MkCopiedHeadOrigin _ _ _ _ fires _ originalOccurrence inputs _ =>
      carryCopiedStage ne ke actor tag fires originalOccurrence cell found inputs remaining accum view life step rest suffix

0 observedForwardGenerator :
  {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
  {start, end : SystemState name key value world error} -> {trace : Transitions start end} ->
  (stage : IteratorStage name key world error value actor trace) -> (probe : EffectState name key value world) ->
  traceGeneratorMap (IteratorForwardGenerator stage) probe = map (\(output, _, _) => output) (iteratorStageEffect stage probe)
observedForwardGenerator (StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ = Refl

0 runObservedInverse :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  EffectState name key value world ->
  Maybe (EffectState name key value world, PartialEffectMap name key value world, IteratorContinuation key value world error) ->
  Maybe (EffectState name key value world)
runObservedInverse _ Nothing = Nothing
runObservedInverse probe (Just (_, inverse, _)) = inverse probe

0 observedYieldedGenerator :
  {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
  {start, end : SystemState name key value world error} -> {trace : Transitions start end} ->
  (stage : IteratorStage name key world error value actor trace) -> (origin, probe : EffectState name key value world) ->
  traceGeneratorMap (IteratorYieldedGenerator stage origin) probe = runObservedInverse {error} probe (iteratorStageEffect stage origin)
observedYieldedGenerator {name} {key} {world} {error} {value}
    (StageFromAdvance ne ke actor tag checked occurs cell found remaining accum view life step rest suffix) origin probe =
  read (iteratorStageEffectData ne ke actor cell view step rest origin) Refl
  where
    0 read : (seen : Maybe (EffectState name key value world, PartialEffectMap name key value world, IteratorContinuation key value world error)) ->
      iteratorStageEffectData ne ke actor cell view step rest origin = seen ->
      traceGeneratorMap (IteratorYieldedGenerator (StageFromAdvance ne ke actor tag checked occurs cell found remaining accum view life step rest suffix) origin) probe =
      runObservedInverse {error} probe (iteratorStageEffectData ne ke actor cell view step rest origin)
    read Nothing exact = rewrite exact in Refl
    read (Just (_, _, _)) exact = rewrite exact in Refl

||| Projection transfers ONLY ambient silence. Any defined probe of a
||| copied generator has the identical runtime descriptor on the source
||| tape, not a transported step firing or independent commutation square.
export
0 copiedReachedSilence :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {lStart, lEnd, rStart, rEnd : SystemState name key value world error} ->
  {original : Transitions lStart lEnd} -> {projected : Transitions rStart rEnd} ->
  CopiedReachedTape ne ke original projected -> TraceNoAmbientWrites original -> TraceNoAmbientWrites projected
copiedReachedSilence copied silent actor (ActualForwardGenerator before afterState ne ke action tag checked occurs owner) probe output ran =
  case copiedHeadOrigin copied (Fired ne ke action tag checked) occurs of
    MkCopiedHeadOrigin earlier later _ _ originalFires _ originalOccurrence inputs safe =>
      silent actor (ActualForwardGenerator earlier later ne ke action tag originalFires originalOccurrence owner) probe output
        (trans (copiedRuleEffect ne ke action tag earlier before inputs safe probe) ran)
copiedReachedSilence copied silent actor (IteratorForwardGenerator stage) probe output ran =
  case copiedIteratorStage copied stage of
    (prior ** same) => silent actor (IteratorForwardGenerator prior) probe output
      (trans (observedForwardGenerator prior probe) (trans (cong (map (\(forwarded, _, _) => forwarded)) (same probe))
        (trans (sym (observedForwardGenerator stage probe)) ran)))
copiedReachedSilence {error} copied silent actor (IteratorYieldedGenerator stage origin) probe output ran =
  case copiedIteratorStage copied stage of
    (prior ** same) => silent actor (IteratorYieldedGenerator prior origin) probe output
      (trans (observedYieldedGenerator prior origin probe) (trans (cong (runObservedInverse {error} probe) (same origin))
        (trans (sym (observedYieldedGenerator stage origin probe)) ran)))

export
0 reachedProjectionSilence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} -> {withdrawn : List name} ->
  ReachedTapeData ne ke protocol original -> (seed : ReachedProjectionTape ne ke protocol withdrawn Z original initial) ->
  TraceNoAmbientWrites (projectedTape seed)
reachedProjectionSilence physical seed = copiedReachedSilence (projectedCopiedTape seed) (reachedSilent physical)
