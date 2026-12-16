module DGamma.CP5CanonicalOccurrenceCapital

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCursor
import DGamma.Core

import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native effect capital for a single actual target occurrence, at its own
||| newly reached cut. The origin may come from any position in the source.
public export
record OccurrenceCapital {name, key, world, error : Type} {value : key -> Type}
  {initial, end, before, afterState : SystemState name key value world error}
  (source : Transitions initial end) (targetEdge : Transition before afterState) where
  constructor MkOccurrenceCapital
  0 edgeBefore : SystemState name key value world error
  0 edgeAfter : SystemState name key value world error
  0 originalEdge : Transition edgeBefore edgeAfter
  0 originalOccurs : OccursIn originalEdge source
  0 singletonEffectReplay : RelationalReplayCorrespondence name key world error value
    (MoreTransitions originalEdge NoTransitions) (MoreTransitions targetEdge NoTransitions)

public export
0 OccurrenceCapitalAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {from, to, start, end : SystemState name key value world error} ->
  Transitions from to -> Transitions start end -> Type
OccurrenceCapitalAt source target =
  {before, afterState : _} -> (edge : Transition before afterState) -> OccursIn edge target -> OccurrenceCapital source edge

private
0 singletonIntoSource : {name, key, world, error : Type} -> {value : key -> Type} ->
  {from, to, before, afterState, cutL, cutR : SystemState name key value world error} ->
  {source : Transitions from to} -> {edge : Transition before afterState} ->
  OccursIn edge source -> (selected : Transition cutL cutR) -> OccursIn selected (MoreTransitions edge NoTransitions) ->
  OccursIn selected source
singletonIntoSource actual _ OccursHere = actual
singletonIntoSource _ selected (OccursLater none) = void (noOccurrenceInEmpty none)

private
0 generatorEmbeddingExact : {name, key, world, error : Type} -> {value : key -> Type} ->
  {from, to, start, end : SystemState name key value world error} -> {source : Transitions from to} -> {segment : Transitions start end} ->
  {actor : name} -> (embed : {before, afterState : SystemState name key value world error} ->
    (edge : Transition before afterState) -> OccursIn edge segment -> OccursIn edge source) ->
  (generator : TraceEffectGenerator name key world error value actor segment) -> (input : EffectState name key value world) ->
  traceGeneratorMap (embedTraceGeneratorOccurrence embed generator) input = traceGeneratorMap generator input
generatorEmbeddingExact embed (ActualForwardGenerator _ _ _ _ _ _ _ _ _) input = Refl
generatorEmbeddingExact embed (IteratorForwardGenerator (StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) input = Refl
generatorEmbeddingExact embed (IteratorYieldedGenerator (StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _) input = Refl

private
0 stageEmbeddingExact : {name, key, world, error : Type} -> {value : key -> Type} ->
  {from, to, start, end : SystemState name key value world error} -> {source : Transitions from to} -> {segment : Transitions start end} ->
  {actor : name} -> (embed : {before, afterState : SystemState name key value world error} ->
    (edge : Transition before afterState) -> OccursIn edge segment -> OccursIn edge source) ->
  (stage : IteratorStage name key world error value actor segment) -> (input : EffectState name key value world) ->
  iteratorStageOutcome (embedIteratorStageOccurrence embed stage) input = iteratorStageOutcome stage input
stageEmbeddingExact embed (StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) input = Refl

private
record LocatedLocalGenerator {name, key, world, error : Type} {value : key -> Type}
  {start, end : SystemState name key value world error} {target : Transitions start end} {actor : name}
  (observed : TraceEffectGenerator name key world error value actor target) where
  constructor MkLocatedLocalGenerator
  0 before : SystemState name key value world error
  0 afterState : SystemState name key value world error
  0 edge : Transition before afterState
  0 happens : OccursIn edge target
  0 localGenerator : TraceEffectGenerator name key world error value actor (MoreTransitions edge NoTransitions)
  0 localMapExact : (input : EffectState name key value world) -> traceGeneratorMap localGenerator input = traceGeneratorMap observed input

private
0 locateLocalGenerator : {name, key, world, error : Type} -> {value : key -> Type} ->
  {from, to : SystemState name key value world error} -> {tape : Transitions from to} -> {actor : name} ->
  (g : TraceEffectGenerator name key world error value actor tape) -> LocatedLocalGenerator g
locateLocalGenerator (ActualForwardGenerator first last ne ke action tag ran occurs owner) =
  MkLocatedLocalGenerator first last (Fired ne ke action tag ran) occurs
    (ActualForwardGenerator first last ne ke action tag ran OccursHere owner) (\_ => Refl)
locateLocalGenerator (IteratorForwardGenerator
  (StageFromAdvance {before} {afterState} ne ke actor tag ran occurs fiber found remaining accum view life step rest suffix)) =
  MkLocatedLocalGenerator before afterState (Fired ne ke (LAdvance actor) tag ran) occurs
    (IteratorForwardGenerator (StageFromAdvance ne ke actor tag ran OccursHere fiber found remaining accum view life step rest suffix))
    (\_ => Refl)
locateLocalGenerator (IteratorYieldedGenerator
  (StageFromAdvance {before} {afterState} ne ke actor tag ran occurs fiber found remaining accum view life step rest suffix) input) =
  MkLocatedLocalGenerator before afterState (Fired ne ke (LAdvance actor) tag ran) occurs
    (IteratorYieldedGenerator (StageFromAdvance ne ke actor tag ran OccursHere fiber found remaining accum view life step rest suffix) input)
    (\_ => Refl)

private
record MovedGenerator {name, key, world, error : Type} {value : key -> Type}
  {from, to, start, end : SystemState name key value world error}
  (source : Transitions from to) {target : Transitions start end} {actor : name}
  (observed : TraceEffectGenerator name key world error value actor target) where
  constructor MkMovedGenerator
  0 originalGenerator : TraceEffectGenerator name key world error value actor source
  0 generatorsRelated : (ke : DecEq key) -> PartialMapsRelated (EffectStateEquivalence ke)
    (traceGeneratorMap originalGenerator) (traceGeneratorMap observed)

private
0 assembleGenerator : {name, key, world, error : Type} -> {value : key -> Type} ->
  {from, to, start, end : SystemState name key value world error} -> {source : Transitions from to} -> {target : Transitions start end} ->
  OccurrenceCapitalAt source target -> (actor : name) ->
  (g : TraceEffectGenerator name key world error value actor target) -> MovedGenerator source g
assembleGenerator {name} {key} {world} {error} {value} {from} {to} {source} read actor g =
  atLocal (locateLocalGenerator g)
  where
    0 liftFrom : {b, a : SystemState name key value world error} -> {edge : Transition b a} ->
      (local : TraceEffectGenerator name key world error value actor (MoreTransitions edge NoTransitions)) ->
      ((input : EffectState name key value world) -> traceGeneratorMap local input = traceGeneratorMap g input) ->
      OccurrenceCapital source edge -> MovedGenerator source g
    liftFrom local exact (MkOccurrenceCapital _ _ old present replay) =
      MkMovedGenerator (embedTraceGeneratorOccurrence (singletonIntoSource present) (replayGeneratorOrigin replay actor local))
        related
      where
        0 related : (ke : DecEq key) -> PartialMapsRelated (EffectStateEquivalence ke)
          (traceGeneratorMap (embedTraceGeneratorOccurrence (singletonIntoSource present) (replayGeneratorOrigin replay actor local)))
          (traceGeneratorMap g)
        related ke {x} {y} inputs =
          replace {p = \right => PartialRelated (EffectState name key value world) (EffectStateRelated ke)
            (traceGeneratorMap (embedTraceGeneratorOccurrence (singletonIntoSource present) (replayGeneratorOrigin replay actor local)) x) right}
            (exact y)
            (replace {p = \left => PartialRelated (EffectState name key value world) (EffectStateRelated ke) left (traceGeneratorMap local y)}
              (sym (generatorEmbeddingExact (singletonIntoSource present) (replayGeneratorOrigin replay actor local) x))
              (replayGeneratorMapsRelated replay ke actor local inputs))

    0 atLocal : LocatedLocalGenerator g -> MovedGenerator source g
    atLocal (MkLocatedLocalGenerator _ _ edge occurs local exact) = liftFrom local exact (read edge occurs)

private
record MovedStage {name, key, world, error : Type} {value : key -> Type}
  {from, to, start, end : SystemState name key value world error}
  (source : Transitions from to) {target : Transitions start end} {actor : name}
  (observed : IteratorStage name key world error value actor target) where
  constructor MkMovedStage
  0 originalStage : IteratorStage name key world error value actor source
  0 outcomesExact : (input : EffectState name key value world) -> iteratorStageOutcome observed input = iteratorStageOutcome originalStage input

private
0 assembleStage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {from, to, start, end : SystemState name key value world error} -> {source : Transitions from to} -> {target : Transitions start end} ->
  OccurrenceCapitalAt source target -> (actor : name) ->
  (s : IteratorStage name key world error value actor target) -> MovedStage source s
assembleStage {name} {key} {world} {error} {value} {source} read actor
  (StageFromAdvance {before} {afterState} ne ke actor tag ran occurs fiber found remaining accum view life step rest suffix) =
  liftFrom (read (Fired ne ke (LAdvance actor) tag ran) occurs)
  where
    0 local : IteratorStage name key world error value actor (MoreTransitions
      (Fired {before} {afterState} ne ke (LAdvance actor) tag ran) NoTransitions)
    local = StageFromAdvance ne ke actor tag ran OccursHere fiber found remaining accum view life step rest suffix

    0 liftFrom : OccurrenceCapital source (Fired {before} {afterState} ne ke (LAdvance actor) tag ran) ->
      MovedStage source (StageFromAdvance ne ke actor tag ran occurs fiber found remaining accum view life step rest suffix)
    liftFrom (MkOccurrenceCapital _ _ old present replay) =
      MkMovedStage (embedIteratorStageOccurrence (singletonIntoSource present) (replayIteratorStageOrigin replay actor local))
        (\input => trans (replayIteratorOutcomePreserved replay actor local input)
          (sym (stageEmbeddingExact (singletonIntoSource present) (replayIteratorStageOrigin replay actor local) input)))

||| No chronological embedding premise: actual witnesses for individual
||| target occurrences yield the full arbitrary-origin monoid/stage transport.
export
0 occurrenceCapitalReplay : {name, key, world, error : Type} -> {value : key -> Type} ->
  {from, to, start, end : SystemState name key value world error} -> {source : Transitions from to} -> {target : Transitions start end} ->
  OccurrenceCapitalAt source target -> RelationalReplayCorrespondence name key world error value source target
occurrenceCapitalReplay read = MkRelationalReplayCorrespondence
  (\actor, g => originalGenerator (assembleGenerator read actor g))
  (\ke, actor, g => generatorsRelated (assembleGenerator read actor g) ke)
  (\actor, s => originalStage (assembleStage read actor s))
  (\actor, s => outcomesExact (assembleStage read actor s))

export
0 independenceFromOccurrenceCapital : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ke : DecEq key) -> {from, to, start, end : SystemState name key value world error} ->
  {source : Transitions from to} -> {target : Transitions start end} ->
  OccurrenceCapitalAt source target -> TraceIndependent name key world error value ke source ->
  TraceIndependent name key world error value ke target
independenceFromOccurrenceCapital ke read independent = traceIndependentAfterRelationalReplaySpike ke (occurrenceCapitalReplay read) independent

private
0 singletonNoIterator : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} -> (edge : Transition before afterState) ->
  isLifecycleAction (transitionAction edge) = False -> {actor : name} ->
  IteratorStage name key world error value actor (MoreTransitions edge NoTransitions) -> Void
singletonNoIterator _ notLifecycle (StageFromAdvance _ _ _ _ _ OccursHere _ _ _ _ _ _ _ _ _) = absurd notLifecycle
singletonNoIterator _ _ (StageFromAdvance _ _ _ _ _ (OccursLater none) _ _ _ _ _ _ _ _ _) = noOccurrenceInEmpty none

private
0 controlMapExact : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (action : Action name key value world error) ->
  isLifecycleAction action = False -> (beforeL, beforeR : SystemState name key value world error) -> (tagL, tagR : RuleTag) ->
  (input : EffectState name key value world) -> partialEffectMapFor ne ke action tagL beforeL input = partialEffectMapFor ne ke action tagR beforeR input
controlMapExact ne ke (OInsert _ _ _) _ _ _ _ _ _ = Refl
controlMapExact ne ke (ORetire _) _ _ _ _ _ _ = Refl
controlMapExact ne ke (ORemove _) _ _ _ _ _ _ = Refl
controlMapExact ne ke (LBegin _) Refl _ _ _ _ _ impossible
controlMapExact ne ke (LAdvance _) Refl _ _ _ _ _ impossible
controlMapExact ne ke (LDivert _) Refl _ _ _ _ _ impossible
controlMapExact ne ke (LLeave _) Refl _ _ _ _ _ impossible
controlMapExact ne ke (LUnload _) Refl _ _ _ _ _ impossible

||| Rechecking a command at a distant cut does not introduce any new
||| Definition-60 generators. In particular O-Insert/O-Remove are the native
||| table resets, not silently replaced by identity on arbitrary effect states.
export
0 recheckedControlReplay : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (action : Action name key value world error) ->
  {beforeL, afterL, beforeR, afterR : SystemState name key value world error} -> (tagL, tagR : RuleTag) ->
  (checkedL : checkedApplyAction @{ne} @{ke} action beforeL = Just (tagL, afterL)) ->
  (checkedR : checkedApplyAction @{ne} @{ke} action beforeR = Just (tagR, afterR)) ->
  isLifecycleAction action = False -> RelationalReplayCorrespondence name key world error value
    (MoreTransitions (Fired {before = beforeL} {afterState = afterL} ne ke action tagL checkedL) NoTransitions)
    (MoreTransitions (Fired {before = beforeR} {afterState = afterR} ne ke action tagR checkedR) NoTransitions)
recheckedControlReplay {name} {key} {world} {error} {value} ne ke action {beforeL} {afterL} {beforeR} {afterR} tagL tagR checkedL checkedR notLife =
  MkRelationalReplayCorrespondence original related
    (\actor, stage => void (singletonNoIterator (Fired ne ke action tagR checkedR) notLife stage))
    (\actor, stage, _ => void (singletonNoIterator (Fired ne ke action tagR checkedR) notLife stage))
  where
    0 original : (actor : name) ->
      TraceEffectGenerator name key world error value actor (MoreTransitions (Fired {before = beforeR} {afterState = afterR} ne ke action tagR checkedR) NoTransitions) ->
      TraceEffectGenerator name key world error value actor (MoreTransitions (Fired {before = beforeL} {afterState = afterL} ne ke action tagL checkedL) NoTransitions)
    original actor (ActualForwardGenerator _ _ _ _ _ _ _ OccursHere owner) =
      ActualForwardGenerator beforeL afterL ne ke action tagL checkedL OccursHere owner
    original actor (ActualForwardGenerator _ _ _ _ _ _ _ (OccursLater none) _) = void (noOccurrenceInEmpty none)
    original actor (IteratorForwardGenerator stage) = void (singletonNoIterator (Fired ne ke action tagR checkedR) notLife stage)
    original actor (IteratorYieldedGenerator stage _) = void (singletonNoIterator (Fired ne ke action tagR checkedR) notLife stage)

    0 exact : (actor : name) ->
      (g : TraceEffectGenerator name key world error value actor
        (MoreTransitions (Fired {before = beforeR} {afterState = afterR} ne ke action tagR checkedR) NoTransitions)) ->
      (input : EffectState name key value world) -> traceGeneratorMap (original actor g) input = traceGeneratorMap g input
    exact actor (ActualForwardGenerator _ _ _ _ _ _ _ OccursHere _) input = controlMapExact ne ke action notLife beforeL beforeR tagL tagR input
    exact actor (ActualForwardGenerator _ _ _ _ _ _ _ (OccursLater none) _) _ = void (noOccurrenceInEmpty none)
    exact actor (IteratorForwardGenerator stage) _ = void (singletonNoIterator (Fired ne ke action tagR checkedR) notLife stage)
    exact actor (IteratorYieldedGenerator stage _) _ = void (singletonNoIterator (Fired ne ke action tagR checkedR) notLife stage)

    0 related : (observe : DecEq key) -> (actor : name) ->
      (g : TraceEffectGenerator name key world error value actor
        (MoreTransitions (Fired {before = beforeR} {afterState = afterR} ne ke action tagR checkedR) NoTransitions)) ->
      PartialMapsRelated (EffectStateEquivalence observe) (traceGeneratorMap (original actor g)) (traceGeneratorMap g)
    related observe actor g {x} {y} inputs = replace
      {p = \first => PartialRelated (EffectState name key value world) (EffectStateRelated observe) first (traceGeneratorMap g y)}
      (sym (exact actor g x)) (replayTraceGeneratorMapRespects observe g inputs)

export
0 widenOccurrenceCapital : {name, key, world, error : Type} -> {value : key -> Type} ->
  {from, to, start, end, before, afterState : SystemState name key value world error} ->
  {source : Transitions from to} -> {larger : Transitions start end} -> {edge : Transition before afterState} ->
  ({p, q : SystemState name key value world error} -> (step : Transition p q) -> OccursIn step source -> OccursIn step larger) ->
  OccurrenceCapital source edge -> OccurrenceCapital larger edge
widenOccurrenceCapital embed (MkOccurrenceCapital before afterState old occurs replay) =
  MkOccurrenceCapital before afterState old (embed old occurs) replay

export
0 identicalOccurrenceCapital : {name, key, world, error : Type} -> {value : key -> Type} ->
  {from, to, before, afterState : SystemState name key value world error} -> {source : Transitions from to} ->
  (step : Transition before afterState) -> OccursIn step source -> OccurrenceCapital source step
identicalOccurrenceCapital {before} {afterState} step occurs =
  MkOccurrenceCapital before afterState step occurs (identityRelationalReplayCorrespondence (MoreTransitions step NoTransitions))

export
0 occurrenceAppendLeft : {name, key, world, error : Type} -> {value : key -> Type} ->
  {start, cut, end, before, afterState : SystemState name key value world error} -> {edge : Transition before afterState} ->
  (prior : Transitions start cut) -> (suffix : Transitions cut end) -> OccursIn edge prior -> OccursIn edge (appendTransitions prior suffix)
occurrenceAppendLeft (MoreTransitions _ _) _ OccursHere = OccursHere
occurrenceAppendLeft (MoreTransitions _ remaining) suffix (OccursLater later) = OccursLater (occurrenceAppendLeft remaining suffix later)

export
0 occurrenceAppendRight : {name, key, world, error : Type} -> {value : key -> Type} ->
  {start, cut, end, before, afterState : SystemState name key value world error} -> {edge : Transition before afterState} ->
  (prior : Transitions start cut) -> (suffix : Transitions cut end) -> OccursIn edge suffix -> OccursIn edge (appendTransitions prior suffix)
occurrenceAppendRight NoTransitions suffix present = present
occurrenceAppendRight (MoreTransitions _ rest) suffix present = OccursLater (occurrenceAppendRight rest suffix present)

export
0 occurrenceAppendCases : {name, key, world, error : Type} -> {value : key -> Type} ->
  {start, cut, end, before, afterState : SystemState name key value world error} -> {edge : Transition before afterState} ->
  (prior : Transitions start cut) -> (suffix : Transitions cut end) -> OccursIn edge (appendTransitions prior suffix) ->
  Either (OccursIn edge prior) (OccursIn edge suffix)
occurrenceAppendCases NoTransitions suffix present = Right present
occurrenceAppendCases (MoreTransitions _ _) suffix OccursHere = Left OccursHere
occurrenceAppendCases (MoreTransitions _ rest) suffix (OccursLater later) = case occurrenceAppendCases rest suffix later of
  Left earlier => Left (OccursLater earlier)
  Right present => Right present

export
0 occurrenceCapitalAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {from, to, start, cut, end : SystemState name key value world error} -> {source : Transitions from to} ->
  (prior : Transitions start cut) -> (suffix : Transitions cut end) ->
  OccurrenceCapitalAt source prior -> OccurrenceCapitalAt source suffix -> OccurrenceCapitalAt source (appendTransitions prior suffix)
occurrenceCapitalAppend prior suffix earlier later edge present = case occurrenceAppendCases prior suffix present of
  Left found => earlier edge found
  Right found => later edge found

||| Candidate/original cursor readback deliberately forgets the accumulator,
||| owned table and retirement bit. All forward/yielded generators depend
||| only on the common component, literal suffix and committed view.
public export
record AdvanceCursorPair {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (actor : name) (beforeL, beforeR : SystemState name key value world error) where
  constructor MkAdvanceCursorPair
  component : Component key value world error
  parentL : Parent name
  parentR : Parent name
  bitL : Bool
  bitR : Bool
  tableL : OwnedTable key value (componentProvisions component)
  tableR : OwnedTable key value (componentProvisions component)
  remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))
  undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)
  undoR : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)
  cursorView : View name (dependencies (componentDependencies component))
  0 cursorL : lookupFiber @{ne} actor (registry beforeL) = Just (MkFiber component parentL bitL tableL (Reloading remaining undoL cursorView))
  0 cursorR : lookupFiber @{ne} actor (registry beforeR) = Just (MkFiber component parentR bitR tableR (Reloading remaining undoR cursorView))

private
0 cursorMapExact : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> {beforeL, beforeR : SystemState name key value world error} ->
  AdvanceCursorPair ne actor beforeL beforeR -> (tag : RuleTag) -> (point : EffectState name key value world) ->
  partialEffectMapFor ne ke (LAdvance actor) tag beforeL point = partialEffectMapFor ne ke (LAdvance actor) tag beforeR point
cursorMapExact {name} {key} {world} {error} {value} ne ke actor {beforeL} {beforeR}
  (MkAdvanceCursorPair c p q r s a b rem undoL undoR view foundL foundR) tag point = exact tag
  where
    0 raw : advanceRuntimeEffectMap ne ke actor beforeL point = advanceRuntimeEffectMap ne ke actor beforeR point
    raw = rewrite foundL in rewrite foundR in check rem
      where
        0 check : (suffix : List (StepEffect key value world error (dependencies (componentDependencies c)) (componentProvisions c))) ->
          fiberAdvanceRuntimeEffectMap ne ke actor (MkFiber c p r a (Reloading suffix undoL view)) point =
          fiberAdvanceRuntimeEffectMap ne ke actor (MkFiber c q s b (Reloading suffix undoR view)) point
        check [] = Refl
        check (step :: rest) = common (resolveEffectValues @{ke} (dependencies (componentDependencies c)) view point) Refl
          where
            0 common : (seen : Maybe (DepValues key value (dependencies (componentDependencies c)))) ->
              resolveEffectValues @{ke} (dependencies (componentDependencies c)) view point = seen ->
              fiberAdvanceRuntimeEffectMap ne ke actor (MkFiber c p r a (Reloading (step :: rest) undoL view)) point =
              fiberAdvanceRuntimeEffectMap ne ke actor (MkFiber c q s b (Reloading (step :: rest) undoR view)) point
            common Nothing observed = rewrite observed in Refl
            common (Just capability) observed = rewrite observed in Refl

    0 exact : (rule : RuleTag) -> partialEffectMapFor ne ke (LAdvance actor) rule beforeL point =
      partialEffectMapFor ne ke (LAdvance actor) rule beforeR point
    exact OInsertTag = Refl
    exact ORetireTag = Refl
    exact ORemoveTag = Refl
    exact LBeginTag = Refl
    exact LIterTag = raw
    exact LFinishTag = raw
    exact LDivertTag = raw
    exact LRaiseTag = Refl
    exact LLeaveTag = Refl
    exact LUnloadTag = Refl

||| Replay the same supported iterator cursor at an independently reached
||| boundary. Provenance is singleton-native and covers every reachable
||| future stage and every arbitrary-origin yielded inverse.
export
0 recheckedAdvanceReplay : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (tag : RuleTag) ->
  {beforeL, afterL, beforeR, afterR : SystemState name key value world error} ->
  (ranL : checkedApplyAction @{ne} @{ke} (LAdvance actor) beforeL = Just (tag, afterL)) ->
  (ranR : checkedApplyAction @{ne} @{ke} (LAdvance actor) beforeR = Just (tag, afterR)) ->
  AdvanceCursorPair ne actor beforeL beforeR -> RelationalReplayCorrespondence name key world error value
    (MoreTransitions (Fired {before = beforeL} {afterState = afterL} ne ke (LAdvance actor) tag ranL) NoTransitions)
    (MoreTransitions (Fired {before = beforeR} {afterState = afterR} ne ke (LAdvance actor) tag ranR) NoTransitions)
recheckedAdvanceReplay {name} {key} {world} {error} {value} ne ke actor tag {beforeL} {afterL} {beforeR} {afterR} ranL ranR
  (MkAdvanceCursorPair c p q r s a b rem undoL undoR view foundL foundR) =
  singletonAdvanceRAR ne ke actor tag beforeL afterL beforeR afterR ranL ranR (MkSingletonAdvanceStageReplayFamily origin) related
  where
    0 origin : (selected : name) -> (stage : IteratorStage name key world error value selected
        (MoreTransitions (Fired {before = beforeR} {afterState = afterR} ne ke (LAdvance actor) tag ranR) NoTransitions)) ->
      LocatedSingletonAdvanceStageReplay name key world error value
        (MoreTransitions (Fired {before = beforeL} {afterState = afterL} ne ke (LAdvance actor) tag ranL) NoTransitions)
        (MoreTransitions (Fired {before = beforeR} {afterState = afterR} ne ke (LAdvance actor) tag ranR) NoTransitions) selected stage
    origin _ (StageFromAdvance _ _ _ _ _ OccursHere member lookup remaining accum committed phase step rest suffix) =
      case justInjective (trans (sym foundR) lookup) of
        Refl => case phase of
          Refl => MkLocatedSingletonAdvanceStageReplay
            (StageFromAdvance ne ke actor tag ranL OccursHere (MkFiber c p r a (Reloading rem undoL view))
              foundL rem undoL view Refl step rest suffix) (\_ => Refl)
    origin selected (StageFromAdvance _ _ _ _ _ (OccursLater none) _ _ _ _ _ _ _ _ _) = void (noOccurrenceInEmpty none)

    0 related : PartialMapsRelated (EffectStateEquivalence ke)
      (partialEffectMap (Fired {before = beforeL} {afterState = afterL} ne ke (LAdvance actor) tag ranL))
      (partialEffectMap (Fired {before = beforeR} {afterState = afterR} ne ke (LAdvance actor) tag ranR))
    related {x} {y} inputs = replace {p = \first => PartialRelated (EffectState name key value world) (EffectStateRelated ke)
      first (partialEffectMapFor ne ke (LAdvance actor) tag beforeR y)}
      (sym (cursorMapExact ne ke actor (MkAdvanceCursorPair c p q r s a b rem undoL undoR view foundL foundR) tag x))
      (replayTraceGeneratorMapRespects ke (ActualForwardGenerator beforeR afterR ne ke (LAdvance actor) tag ranR
        (the (OccursIn (Fired ne ke (LAdvance actor) tag ranR) (MoreTransitions (Fired {before = beforeR} {afterState = afterR} ne ke (LAdvance actor) tag ranR) NoTransitions)) OccursHere) Refl) inputs)

public export
record EmptyAdvanceCursor {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (actor : name) (before : SystemState name key value world error) where
  constructor MkEmptyAdvanceCursor
  emptyComponent : Component key value world error
  emptyParent : Parent name
  emptyBit : Bool
  emptyTable : OwnedTable key value (componentProvisions emptyComponent)
  emptyUndo : LocalState key value world (componentProvisions emptyComponent) -> LocalState key value world (componentProvisions emptyComponent)
  emptyView : View name (dependencies (componentDependencies emptyComponent))
  0 emptyFound : lookupFiber @{ne} actor (registry before) =
    Just (MkFiber emptyComponent emptyParent emptyBit emptyTable (Reloading [] emptyUndo emptyView))

private
0 emptyFinishIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> {before : SystemState name key value world error} ->
  EmptyAdvanceCursor ne actor before -> (point : EffectState name key value world) ->
  partialEffectMapFor ne ke (LAdvance actor) LFinishTag before point = Just point
emptyFinishIdentity ne ke actor (MkEmptyAdvanceCursor _ _ _ _ _ _ found) point = rewrite found in Refl

private
0 noStageAtEmptyFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> {before, afterState : SystemState name key value world error} ->
  (ran : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (LFinishTag, afterState)) ->
  EmptyAdvanceCursor ne actor before -> {selected : name} -> IteratorStage name key world error value selected
    (MoreTransitions (Fired {before} {afterState} ne ke (LAdvance actor) LFinishTag ran) NoTransitions) -> Void
noStageAtEmptyFinish ne ke actor ran (MkEmptyAdvanceCursor _ _ _ _ _ _ found)
  (StageFromAdvance _ _ _ _ _ OccursHere _ foundStage remaining accum view phase step rest suffix) =
  case justInjective (trans (sym found) foundStage) of
    Refl => emptySuffix (replace {p = \program => ReachableSuffix program (step :: rest)} (sym (cong (\life => case life of Reloading program _ _ => program; _ => []) phase)) suffix)
  where
    0 emptySuffix : ReachableSuffix [] (step :: rest) -> Void
    emptySuffix SuffixHere impossible
    emptySuffix (SuffixLater _) impossible
noStageAtEmptyFinish ne ke actor ran cursor (StageFromAdvance _ _ _ _ _ (OccursLater none) _ _ _ _ _ _ _ _ _) = void (noOccurrenceInEmpty none)

||| Empty-program Finish has no iterator stage, and its actual forward map is
||| identity even if the two native installed views are not empty or equal.
export
0 recheckedEmptyFinishReplay : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {beforeL, afterL, beforeR, afterR : SystemState name key value world error} ->
  (ranL : checkedApplyAction @{ne} @{ke} (LAdvance actor) beforeL = Just (LFinishTag, afterL)) ->
  (ranR : checkedApplyAction @{ne} @{ke} (LAdvance actor) beforeR = Just (LFinishTag, afterR)) ->
  EmptyAdvanceCursor ne actor beforeL -> EmptyAdvanceCursor ne actor beforeR ->
  RelationalReplayCorrespondence name key world error value
    (MoreTransitions (Fired {before = beforeL} {afterState = afterL} ne ke (LAdvance actor) LFinishTag ranL) NoTransitions)
    (MoreTransitions (Fired {before = beforeR} {afterState = afterR} ne ke (LAdvance actor) LFinishTag ranR) NoTransitions)
recheckedEmptyFinishReplay {name} {key} {world} {error} {value} ne ke actor {beforeL} {afterL} {beforeR} {afterR} ranL ranR left right =
  singletonAdvanceRAR ne ke actor LFinishTag beforeL afterL beforeR afterR ranL ranR
    (MkSingletonAdvanceStageReplayFamily (\_, stage => void (noStageAtEmptyFinish ne ke actor ranR right stage))) same
  where
    0 same : PartialMapsRelated (EffectStateEquivalence ke)
      (partialEffectMapFor ne ke (LAdvance actor) LFinishTag beforeL)
      (partialEffectMapFor ne ke (LAdvance actor) LFinishTag beforeR)
    same {x} {y} related = rewrite emptyFinishIdentity ne ke actor left x in
      rewrite emptyFinishIdentity ne ke actor right y in PartialDefined related

||| The original label oracle is not a map-law premise: read the real
||| occurrence and align its dictionaries, then derive the native generator
||| correspondence at the two checked cuts.
export
0 capitalOfRecheckedControlOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (action : Action name key value world error) ->
  isLifecycleAction action = False ->
  {initial, end, before, afterState : SystemState name key value world error} -> {source : Transitions initial end} ->
  AlignedTransitions name key world error value ne ke source -> ActionOccurs action source ->
  (tag : RuleTag) -> (ran : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
  OccurrenceCapital source (Fired {before} {afterState} ne ke action tag ran)
capitalOfRecheckedControlOccurrence ne ke action control
  (AlignedStep {first} {middle} actual actualTag checked tail _) (ActionOccursHere _ _ exact) tag ran = finish actual exact checked OccursHere
  where
    0 finish : (label : Action name key value world error) -> label = action ->
      (ranOld : checkedApplyAction @{ne} @{ke} label first = Just (actualTag, middle)) ->
      OccursIn (Fired {before = first} {afterState = middle} ne ke label actualTag ranOld)
        (MoreTransitions (Fired {before = first} {afterState = middle} ne ke actual actualTag checked) tail) ->
      OccurrenceCapital (MoreTransitions (Fired {before = first} {afterState = middle} ne ke actual actualTag checked) tail)
        (Fired {before} {afterState} ne ke action tag ran)
    finish _ Refl ranOld present = MkOccurrenceCapital first middle (Fired ne ke action actualTag ranOld) present
      (recheckedControlReplay ne ke action actualTag tag ranOld ran control)
capitalOfRecheckedControlOccurrence ne ke action control (AlignedStep _ _ _ _ aligned) (ActionOccursLater _ _ later) tag ran =
  widenOccurrenceCapital (\_, occurs => OccursLater occurs) (capitalOfRecheckedControlOccurrence ne ke action control aligned later tag ran)

private
0 beginNotAdvance : {name, key, world, error : Type} -> {value : key -> Type} ->
  (actor, other : name) -> Not (the (Action name key value world error) (LBegin actor) = LAdvance other)
beginNotAdvance actor other Refl impossible

private
0 recheckedBeginCapital : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {initial, end, beforeL, afterL, beforeR, afterR : SystemState name key value world error} -> {source : Transitions initial end} ->
  (tagL, tagR : RuleTag) -> (ranL : checkedApplyAction @{ne} @{ke} (LBegin actor) beforeL = Just (tagL, afterL)) ->
  (ranR : checkedApplyAction @{ne} @{ke} (LBegin actor) beforeR = Just (tagR, afterR)) ->
  OccursIn (Fired {before = beforeL} {afterState = afterL} ne ke (LBegin actor) tagL ranL) source ->
  OccurrenceCapital source (Fired {before = beforeR} {afterState = afterR} ne ke (LBegin actor) tagR ranR)
recheckedBeginCapital ne ke actor {beforeL} {afterL} {beforeR} {afterR} {source} tagL tagR ranL ranR occurs =
  verify tagL tagR (same beforeL afterL tagL ranL) (same beforeR afterR tagR ranR) ranL ranR occurs
  where
    0 same : (b, a : SystemState name key value world error) -> (tag : RuleTag) ->
      checkedApplyAction @{ne} @{ke} (LBegin actor) b = Just (tag, a) -> tag = LBeginTag
    same b a tag ran = rawBeginTag ne ke actor b a tag (checkedActionProjects ne ke (LBegin actor) b a tag ran)

    0 verify : (t, u : RuleTag) -> t = LBeginTag -> u = LBeginTag ->
      (ranOld : checkedApplyAction @{ne} @{ke} (LBegin actor) beforeL = Just (t, afterL)) ->
      (ranNew : checkedApplyAction @{ne} @{ke} (LBegin actor) beforeR = Just (u, afterR)) ->
      OccursIn (Fired {before = beforeL} {afterState = afterL} ne ke (LBegin actor) t ranOld) source ->
      OccurrenceCapital source (Fired {before = beforeR} {afterState = afterR} ne ke (LBegin actor) u ranNew)
    verify LBeginTag LBeginTag Refl Refl ranOld ranNew present =
      MkOccurrenceCapital beforeL afterL (Fired ne ke (LBegin actor) LBeginTag ranOld) present
        (singletonNonAdvanceRAR ne ke (LBegin actor) LBeginTag beforeL afterL beforeR afterR ranOld ranNew
          (beginNotAdvance actor) PartialDefined)

||| L-Begin is a native control-only edit. Its chosen run inherits the
||| original native generator, even if the scope/opening cuts differ.
export
0 capitalOfRecheckedBeginOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {initial, end, before, afterState : SystemState name key value world error} -> {source : Transitions initial end} ->
  AlignedTransitions name key world error value ne ke source -> ActionOccurs (LBegin actor) source ->
  (tag : RuleTag) -> (ran : checkedApplyAction @{ne} @{ke} (LBegin actor) before = Just (tag, afterState)) ->
  OccurrenceCapital source (Fired {before} {afterState} ne ke (LBegin actor) tag ran)
capitalOfRecheckedBeginOccurrence ne ke actor
  (AlignedStep {first} {middle} actual actualTag checked tail _) (ActionOccursHere _ _ exact) tag ran = finish actual exact checked OccursHere
  where
    0 finish : (label : Action name key value world error) -> label = LBegin actor ->
      (ranOld : checkedApplyAction @{ne} @{ke} label first = Just (actualTag, middle)) ->
      OccursIn (Fired {before = first} {afterState = middle} ne ke label actualTag ranOld)
        (MoreTransitions (Fired {before = first} {afterState = middle} ne ke actual actualTag checked) tail) ->
      OccurrenceCapital (MoreTransitions (Fired {before = first} {afterState = middle} ne ke actual actualTag checked) tail)
        (Fired {before} {afterState} ne ke (LBegin actor) tag ran)
    finish _ Refl ranOld present = recheckedBeginCapital ne ke actor actualTag tag ranOld ran present
capitalOfRecheckedBeginOccurrence ne ke actor (AlignedStep _ _ _ _ aligned) (ActionOccursLater _ _ later) tag ran =
  widenOccurrenceCapital (\_, occurs => OccursLater occurs) (capitalOfRecheckedBeginOccurrence ne ke actor aligned later tag ran)
