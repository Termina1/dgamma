module DGamma.CP5NativeEpisodeSeparation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RecoveryAccumulator
import DGamma.CP4DeletionFrameCore
import DGamma.CP5RawClosingRankSpike
import DGamma.CP3
import Data.Maybe

import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Resolving the stage's frozen view must read every declared provider.
0 resetBreaksResolution :
  {name, key, world : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (deps : List key) -> (view : View name deps) ->
  (provider : name) -> Elem provider (viewProviders view) ->
  (state : EffectState name key value world) ->
  resolveEffectValues @{keyEq} deps view (setEffectTable @{nameEq} provider emptyContext state) = Nothing
resetBreaksResolution nameEq keyEq [] EmptyView provider occurs state = void (absent occurs)
  where
    0 absent : {a : Type} -> {x : a} -> Elem x [] -> Void
    absent Here impossible
    absent (There _) impossible
resetBreaksResolution nameEq keyEq (k :: ks) (ProviderView provider tail) provider Here state =
  rewrite effectTableAfterSetSelf nameEq provider emptyContext state in Refl
resetBreaksResolution nameEq keyEq (k :: ks) (ProviderView here tail) provider (There later) state =
  checkHead (lookupBinding @{keyEq} k (effectTables (setEffectTable @{nameEq} provider emptyContext state) here)) Refl
  where
    0 checkHead : (observed : Maybe (value k)) ->
      lookupBinding @{keyEq} k (effectTables (setEffectTable @{nameEq} provider emptyContext state) here) = observed ->
      resolveEffectValues @{keyEq} (k :: ks) (ProviderView here tail)
        (setEffectTable @{nameEq} provider emptyContext state) = Nothing
    checkHead Nothing headSame = rewrite headSame in Refl
    checkHead (Just v) headSame = rewrite headSame in
      rewrite resetBreaksResolution nameEq keyEq ks tail provider later state in Refl

public export
stageViewProviders :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} -> {actor : name} ->
  IteratorStage name key world error value actor trace -> List name
stageViewProviders (StageFromAdvance _ _ _ _ _ _ _ _ _ _ view _ _ _ _) = viewProviders view

0 resetMakesStageUnavailable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} -> {actor : name} ->
  (nameEq : DecEq name) ->
  (stage : IteratorStage name key world error value actor trace) ->
  (provider : name) -> Elem provider (stageViewProviders stage) ->
  (state : EffectState name key value world) ->
  iteratorStageOutcome stage (setEffectTable @{nameEq} provider emptyContext state) = Nothing
resetMakesStageUnavailable resetEq
  (StageFromAdvance nameEq keyEq actor tag equation occurs fiber found remaining
    accumulator view lifecycle step rest suffix) provider uses state =
  rewrite resetBreaksResolution resetEq keyEq
    (dependencies (componentDependencies (fiberComponent fiber))) view provider uses state in Refl

0 noOutcomeAfterUnavailable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {keyEq : DecEq key} -> {0 observed : Maybe (IteratorStageOutcome name key value world error)} ->
  IteratorOutcomeAgreement name key value world error keyEq Nothing observed -> observed = Nothing
noOutcomeAfterUnavailable IteratorOutcomesUndefined = Refl

0 noOutcomeAtResetProvider :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {keyEq : DecEq key} -> {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (0 independent : TraceIndependent name key world error value keyEq trace) ->
  (actor, provider : name) -> Not (actor = provider) ->
  (stage : IteratorStage name key world error value actor trace) ->
  Elem provider (stageViewProviders stage) ->
  (nameEq : DecEq name) ->
  (reset : TraceEffectTransformation name key world error value provider trace) ->
  (origin : EffectState name key value world) ->
  runTraceEffectTransformation reset origin = Just (setEffectTable @{nameEq} provider emptyContext origin) ->
  iteratorStageOutcome stage origin = Nothing
noOutcomeAtResetProvider {name} {key} {world} {error} {value} {keyEq} {trace}
  independent actor provider distinct stage readsProvider nameEq reset origin resetExact =
  noOutcomeAfterUnavailable {keyEq}
    (rewrite sym (resetMakesStageUnavailable nameEq stage provider readsProvider origin) in
      afterMove stage (runTraceEffectTransformation reset) origin
        (setEffectTable @{nameEq} provider emptyContext origin) resetExact
        (iteratorYieldsStable independent actor provider distinct stage reset origin))
  where
    0 afterMove : (current : IteratorStage name key world error value actor trace) ->
      (foreign : PartialEffectMap name key value world) ->
      (start, moved : EffectState name key value world) -> foreign start = Just moved ->
      IteratorOutcomeStableUnder keyEq current foreign start ->
      IteratorOutcomeAgreement name key value world error keyEq
        (iteratorStageOutcome current moved) (iteratorStageOutcome current start)
    afterMove current foreign start moved exact stable with (foreign start)
      afterMove current foreign start moved exact stable | Nothing =
        void (nothingIsNotJust exact)
      afterMove current foreign start moved exact stable | Just actual =
        replace {p = \probe => IteratorOutcomeAgreement name key value world error keyEq
          (iteratorStageOutcome current probe) (iteratorStageOutcome current start)}
          (justInjective exact) stable

||| Native Definition 60 quantifies over actual O-Insert maps, not just
||| lifecycle effects. A distinct provider's checked insertion is therefore
||| incompatible with any defined iterator outcome that reads its table.
export
0 insertedProviderExcludesStageOutcome :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {keyEq : DecEq key} -> {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (0 independent : TraceIndependent name key world error value keyEq trace) ->
  (actor, provider : name) -> Not (actor = provider) ->
  (stage : IteratorStage name key world error value actor trace) ->
  Elem provider (stageViewProviders stage) ->
  (nameEq : DecEq name) -> (insertKeyEq : DecEq key) ->
  (before, afterState : SystemState name key value world error) ->
  (parent : Parent name) -> (component : Component key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{insertKeyEq} (OInsert provider parent component) before = Just (tag, afterState)) ->
  (0 occurs : OccursIn (Fired {before} {afterState} nameEq insertKeyEq (OInsert provider parent component) tag checked) trace) ->
  (origin : EffectState name key value world) -> iteratorStageOutcome stage origin = Nothing
insertedProviderExcludesStageOutcome independent actor provider distinct stage readsProvider nameEq insertKeyEq
  before afterState parent component tag checked occurs origin =
  noOutcomeAtResetProvider independent actor provider distinct stage readsProvider nameEq
    (TraceGenerator (ActualForwardGenerator before afterState nameEq insertKeyEq
      (OInsert provider parent component) tag checked occurs Refl)) origin Refl

0 sameOccurrenceDictionaries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 initial, finalState, before, afterState : SystemState name key value world error} ->
  {nameEq, storedNameEq : DecEq name} -> {keyEq, storedKeyEq : DecEq key} ->
  {0 trace : Transitions initial finalState} ->
  {0 action : Action name key value world error} -> {0 tag : RuleTag} ->
  {0 checked : checkedApplyAction @{storedNameEq} @{storedKeyEq} action before = Just (tag, afterState)} ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  OccursIn (Fired {before} {afterState} storedNameEq storedKeyEq action tag checked) trace ->
  (storedNameEq = nameEq, storedKeyEq = keyEq)
sameOccurrenceDictionaries (AlignedStep _ _ _ _ _) OccursHere = (Refl, Refl)
sameOccurrenceDictionaries (AlignedStep _ _ _ _ tail) (OccursLater occurrence) =
  sameOccurrenceDictionaries tail occurrence

0 locateOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 initial, finalState, before, afterState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (edge : Transition before afterState) -> OccursIn edge trace ->
  (prior : Transitions initial before ** following : Transitions afterState finalState **
    appendTransitions prior (MoreTransitions edge following) = trace)
locateOccurrence {trace = MoreTransitions edge following} edge OccursHere = (NoTransitions ** following ** Refl)
locateOccurrence {trace = MoreTransitions head rest} edge (OccursLater next) =
  case locateOccurrence edge next of
    (prior ** following ** splits) => (MoreTransitions head prior ** following ** cong (MoreTransitions head) splits)

0 observedReloadViewInvariant :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before : SystemState name key value world error) ->
  registryWellFormed @{nameEq} @{keyEq} before = True ->
  (fiber : Fiber name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry before) = Just fiber ->
  (remaining : List (StepEffect key value world error
    (dependencies (componentDependencies (fiberComponent fiber))) (componentProvisions (fiberComponent fiber)))) ->
  (older : LocalState key value world (componentProvisions (fiberComponent fiber)) ->
    LocalState key value world (componentProvisions (fiberComponent fiber))) ->
  (view : View name (dependencies (componentDependencies (fiberComponent fiber)))) ->
  fiberLifecycle fiber = Reloading remaining older view ->
  (viewBindingsInvariant {name = name} {key = key} {world = world} {error = error} {value = value}
    @{nameEq} @{keyEq} (dependencies (componentDependencies (fiberComponent fiber))) view (registry before) = True)
observedReloadViewInvariant {name} {key} {world} {error} {value} nameEq keyEq actor
  (MkSystemState ambient (MkCoeffectContext entries unique)) valid
  (MkFiber component parent retired table _) found remaining older view Refl =
  viewsInvariantLookup {name} {key} {world} {error} {value}
    nameEq keyEq actor (MkFiber component parent retired table (Reloading remaining older view))
    entries (MkCoeffectContext entries unique) found
    (wellFormedViewsInvariant {name} {key} {world} {error} {value} nameEq keyEq ambient (MkCoeffectContext entries unique) valid)

0 andL : (x, y : Bool) -> x && y = True -> x = True
andL True y exact = Refl
andL False y exact = exact

0 andR : (x, y : Bool) -> x && y = True -> y = True
andR True y exact = exact
andR False y Refl impossible

0 validViewHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  (fibers : Registry name key value world error) ->
  (k : key) -> (ks : List key) -> (provider : name) -> (tail : View name ks) ->
  (viewProvidersInvariant {name = name} {key = key} {world = world} {error = error} {value = value}
    @{nameEq} {deps = k :: ks} fibers (ProviderView provider tail) = True) ->
  (fiber : Fiber name key value world error **
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} provider fibers = Just fiber,
     stableProvider (fiberLifecycle fiber) = True))
validViewHead {name} {key} {world} {error} {value} nameEq fibers k ks provider tail exact
  with (lookupFiber {name} {key} {value} {world} {error} @{nameEq} provider fibers) proof found
  validViewHead {name} {key} {world} {error} {value} nameEq fibers k ks provider tail exact | Nothing =
    case exact of Refl impossible
  validViewHead {name} {key} {world} {error} {value} nameEq fibers k ks provider tail exact | Just fiber =
    (fiber ** (Refl, andL (stableProvider (fiberLifecycle fiber))
      (viewProvidersInvariant {name = name} {key = key} {world = world} {error = error} {value = value}
        @{nameEq} fibers tail) exact))

0 stableDistinctFromReloading :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (fibers : Registry name key value world error) ->
  (actor, provider : name) -> (consumer, supplier : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor fibers = Just consumer) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} provider fibers = Just supplier) ->
  stableProvider (fiberLifecycle consumer) = False -> stableProvider (fiberLifecycle supplier) = True ->
  Not (actor = provider)
stableDistinctFromReloading nameEq fibers actor actor consumer supplier foundConsumer foundSupplier
  loading stable Refl =
  case trans (sym loading) (trans (cong (\fiber => stableProvider (fiberLifecycle fiber))
    (justInjective (trans (sym foundConsumer) foundSupplier))) stable) of Refl impossible

0 capabilityMeansStageAvailable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (component : Component key value world error) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (step : StepEffect key value world error (dependencies (componentDependencies component))
    (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component))
    (componentProvisions component))) ->
  (origin : EffectState name key value world) ->
  (capability : DepValues key value (dependencies (componentDependencies component))) ->
  resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view origin = Just capability ->
  Not (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest origin = Nothing)
capabilityMeansStageAvailable nameEq keyEq actor component view step rest origin capability resolved unavailable =
  observed (runStepEffect step capability (MkLocalState (effectAmbient origin)
    (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (effectTables origin actor)))) Refl unavailable
  where
    0 observed : (result : Either error
        (LocalState key value world (componentProvisions component),
         LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))) ->
      runStepEffect step capability (MkLocalState (effectAmbient origin)
        (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (effectTables origin actor))) = result ->
      Not (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest origin = Nothing)
    observed (Left err) exact none =
      nothingIsNotJust (trans (sym none) (rewrite resolved in rewrite exact in Refl))
    observed (Right (afterState, undo)) exact none =
      nothingIsNotJust (trans (sym none) (rewrite resolved in rewrite exact in Refl))

0 validViewMeansStageAvailable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (component : Component key value world error) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (step : StepEffect key value world error (dependencies (componentDependencies component))
    (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component))
    (componentProvisions component))) ->
  (before : SystemState name key value world error) ->
  (viewBindingsInvariant {name = name} {key = key} {world = world} {error = error} {value = value}
    @{nameEq} @{keyEq} (dependencies (componentDependencies component)) view (registry before) = True) ->
  Not (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest
    (projectEffectState @{nameEq} before) = Nothing)
validViewMeansStageAvailable {name} {key} {world} {error} {value} nameEq keyEq actor component view step rest before valid =
  fromResolution
    (resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view (projectEffectState @{nameEq} before)) Refl
    (trans (cong isJust (resolveEffectValuesProjected nameEq keyEq (dependencies (componentDependencies component)) view before))
      (andR (viewProvidersInvariant {name = name} {key = key} {world = world} {error = error} {value = value}
        @{nameEq} (registry before) view)
        (isJust (resolveCommittedValues {name = name} {key = key} {world = world} {error = error} {value = value}
          @{nameEq} @{keyEq} (dependencies (componentDependencies component)) view (registry before))) valid))
  where
    0 fromResolution : (result : Maybe (DepValues key value (dependencies (componentDependencies component)))) ->
      resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view
        (projectEffectState @{nameEq} before) = result -> isJust result = True ->
      Not (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest
        (projectEffectState @{nameEq} before) = Nothing)
    fromResolution Nothing exact Refl impossible
    fromResolution (Just capability) exact present =
      capabilityMeansStageAvailable nameEq keyEq actor component view step rest
        (projectEffectState @{nameEq} before) capability exact

0 edgeAtCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 initial, finalState, before, afterState : SystemState name key value world error} ->
  (prior : Transitions initial before) -> (edge : Transition before afterState) ->
  (following : Transitions afterState finalState) ->
  OccursIn edge (appendTransitions prior (MoreTransitions edge following))
edgeAtCut NoTransitions edge following = OccursHere
edgeAtCut (MoreTransitions priorStep prior) edge following = OccursLater (edgeAtCut prior edge following)

0 locatedInsertExcludesStageOutcome :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {keyEq : DecEq key} -> {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (0 independent : TraceIndependent name key world error value keyEq trace) ->
  (actor, provider : name) -> Not (actor = provider) ->
  (stage : IteratorStage name key world error value actor trace) ->
  Elem provider (stageViewProviders stage) ->
  {parent : Parent name} -> {component : Component key value world error} ->
  LocatedActionOccurrence (OInsert provider parent component) trace ->
  (origin : EffectState name key value world) -> iteratorStageOutcome stage origin = Nothing
locatedInsertExcludesStageOutcome independent actor provider distinct stage readsProvider
  (MkLocatedActionOccurrence before afterState prior (Fired nameEq keyEq _ tag checked) following Refl split) origin =
  insertedProviderExcludesStageOutcome independent actor provider distinct stage readsProvider nameEq keyEq
    before afterState _ _ tag checked
    (replace {p = OccursIn (Fired {before} {afterState} nameEq keyEq (OInsert provider _ _) tag checked)}
      split (edgeAtCut prior (Fired {before} {afterState} nameEq keyEq (OInsert provider _ _) tag checked) following)) origin

0 noForeignReadFromEmptyAtCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {0 initial, finalState, before : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (prior : Transitions initial before) -> (following : Transitions before finalState) ->
  appendTransitions prior following = trace ->
  AlignedTransitions name key world error value nameEq keyEq prior ->
  bindings (registry initial) = [] ->
  (0 independent : TraceIndependent name key world error value keyEq trace) ->
  (actor, provider : name) -> Not (actor = provider) ->
  (supplier : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} provider (registry before) = Just supplier) ->
  (stage : IteratorStage name key world error value actor trace) ->
  Elem provider (stageViewProviders stage) ->
  Not (iteratorStageOutcome stage (projectEffectState @{nameEq} before) = Nothing) -> Void
noForeignReadFromEmptyAtCut {name} {key} {world} {error} {value} nameEq keyEq trace prior following split aligned empty
  independent actor provider distinct supplier found stage reads available =
  case rawComponentBirthAtPrefix name key world error value nameEq keyEq trace prior following split aligned empty
    provider supplier found of
      (_ ** birth) => available (locatedInsertExcludesStageOutcome independent actor provider distinct stage reads birth
        (projectEffectState @{nameEq} _))

||| In the existing native assumption, every reachable nonempty iterator
||| stage of an aligned well-formed trace starting empty has an empty view.
||| This does not forbid dependency-bearing components with an empty program.
export
0 independentStageHasEmptyView :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {0 initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  registryWellFormed @{nameEq} @{keyEq} initial = True -> bindings (registry initial) = [] ->
  (0 independent : TraceIndependent name key world error value keyEq trace) ->
  {actor : name} -> (stage : IteratorStage name key world error value actor trace) -> stageViewProviders stage = []
independentStageHasEmptyView nameEq keyEq trace aligned initialValid empty independent
  (StageFromAdvance _ _ _ _ _ _ (MkFiber (MkComponent (MkCoeffectSpec [] _) _ _) _ _ _ _) _ _ _ EmptyView _ _ _ _) = Refl
independentStageHasEmptyView {name} {key} {world} {error} {value} nameEq keyEq trace aligned initialValid empty independent
  (StageFromAdvance {before} {afterState} stageNameEq stageKeyEq actor tag checked occurs
    (MkFiber (MkComponent (MkCoeffectSpec (k :: ks) distinctKeys) provision program) parent retired table life)
    found remaining older (ProviderView provider tail) lifecycle step rest suffix) =
  case sameOccurrenceDictionaries aligned occurs of
    (Refl, Refl) => checkAtStage nameEq keyEq aligned initialValid independent found checked occurs
  where
    0 checkAtStage : (names : DecEq name) -> (keys : DecEq key) ->
      AlignedTransitions name key world error value names keys trace ->
      registryWellFormed @{names} @{keys} initial = True ->
      (0 laws : TraceIndependent name key world error value keys trace) ->
      (present : lookupFiber {name} {key} {value} {world} {error} @{names} actor (registry before) = Just (MkFiber (MkComponent (MkCoeffectSpec (k :: ks) distinctKeys) provision program) parent retired table life)) ->
      (fires : checkedApplyAction @{names} @{keys} (LAdvance actor) before = Just (tag, afterState)) ->
      (occurrence : OccursIn (Fired {before} {afterState} names keys (LAdvance actor) tag fires) trace) ->
      stageViewProviders (StageFromAdvance names keys actor tag fires occurrence
        (MkFiber (MkComponent (MkCoeffectSpec (k :: ks) distinctKeys) provision program) parent retired table life) present remaining older (ProviderView provider tail) lifecycle step rest suffix) = []
    checkAtStage names keys allAligned startValid laws present fires occurrence =
      case locateOccurrence (Fired {before} {afterState} names keys (LAdvance actor) tag fires) occurrence of
        (prior ** following ** split) => void (impossibleCut prior
          (MoreTransitions (Fired {before} {afterState} names keys (LAdvance actor) tag fires) following) split
          (fst (alignedAppendSplit prior
            (MoreTransitions (Fired {before} {afterState} names keys (LAdvance actor) tag fires) following)
            (replace {p = AlignedTransitions name key world error value names keys} (sym split) allAligned))))
      where
        0 impossibleCut : (prior : Transitions initial before) -> (following : Transitions before finalState) ->
          appendTransitions prior following = trace ->
          AlignedTransitions name key world error value names keys prior -> Void
        impossibleCut prior following split priorAligned =
          rejectHead (observedReloadViewInvariant names keys actor before
            (alignedTraceWellFormedEnd names keys prior priorAligned startValid)
            (MkFiber (MkComponent (MkCoeffectSpec (k :: ks) distinctKeys) provision program) parent retired table life) present remaining older (ProviderView provider tail) lifecycle)
          where
            0 rejectHead : (viewBindingsInvariant {name = name} {key = key} {world = world} {error = error} {value = value}
              @{names} @{keys} (dependencies (componentDependencies (fiberComponent (MkFiber (MkComponent (MkCoeffectSpec (k :: ks) distinctKeys) provision program) parent retired table life))))
              (ProviderView provider tail) (registry before) = True) -> Void
            rejectHead valid = case validViewHead names (registry before) _ _ provider tail
              (andL (viewProvidersInvariant {name = name} {key = key} {world = world} {error = error} {value = value}
                @{names} (registry before) (ProviderView provider tail)) _ valid) of
                (supplier ** (providerFound, stable)) =>
                  noForeignReadFromEmptyAtCut names keys trace prior following split priorAligned empty laws actor provider
                    (stableDistinctFromReloading names (registry before) actor provider (MkFiber (MkComponent (MkCoeffectSpec (k :: ks) distinctKeys) provision program) parent retired table life) supplier
                      present providerFound (rewrite lifecycle in Refl) stable)
                    supplier providerFound
                    (StageFromAdvance names keys actor tag fires occurrence (MkFiber (MkComponent (MkCoeffectSpec (k :: ks) distinctKeys) provision program) parent retired table life) present remaining older
                      (ProviderView provider tail) lifecycle step rest suffix) Here
                    (validViewMeansStageAvailable names keys actor (fiberComponent (MkFiber (MkComponent (MkCoeffectSpec (k :: ks) distinctKeys) provision program) parent retired table life))
                      (ProviderView provider tail) step rest before valid)

public export
stageDeclaredDependencies :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} -> {actor : name} ->
  IteratorStage name key world error value actor trace -> List key
stageDeclaredDependencies (StageFromAdvance _ _ _ _ _ _ fiber _ _ _ _ _ _ _ _) =
  dependencies (componentDependencies (fiberComponent fiber))

0 noProvidersNoDependencies : {name, key : Type} -> {deps : List key} ->
  (view : View name deps) -> viewProviders view = [] -> deps = []
noProvidersNoDependencies EmptyView empty = Refl
noProvidersNoDependencies (ProviderView _ _) Refl impossible

||| Native dependency-bearing empty episodes still need their controls, but
||| every captured iterator transition with a nonempty continuation program
||| computes with `NoDepValues`. No added restriction on components is used.
export
0 independentStageHasNoDependencies :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {0 initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  registryWellFormed @{nameEq} @{keyEq} initial = True -> bindings (registry initial) = [] ->
  (0 independent : TraceIndependent name key world error value keyEq trace) ->
  {actor : name} -> (stage : IteratorStage name key world error value actor trace) -> stageDeclaredDependencies stage = []
independentStageHasNoDependencies nameEq keyEq trace aligned initialValid empty independent
  (StageFromAdvance names keys actor tag fires occurs fiber found remaining older view lifecycle step rest suffix) =
  noProvidersNoDependencies view (independentStageHasEmptyView nameEq keyEq trace aligned initialValid empty independent
    (StageFromAdvance names keys actor tag fires occurs fiber found remaining older view lifecycle step rest suffix))
