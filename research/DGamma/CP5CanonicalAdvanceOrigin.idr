module DGamma.CP5CanonicalAdvanceOrigin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalOccurrenceCapital
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalEpisodeRoster

import DGamma.CP5CanonicalCheckedWord

import DGamma.CP5L3R48AdvanceRead
import DGamma.CP5L3R48ReadCheckedAdvance

import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48UndoSpine
import DGamma.CP5NativeEpisodeSeparation
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

public export
expectedAdvanceTag : {stage : Type} -> List stage -> RuleTag
expectedAdvanceTag [] = LFinishTag
expectedAdvanceTag [_] = LFinishTag
expectedAdvanceTag (_ :: _ :: _) = LIterTag

||| One actual L-Advance at a known literal iterator cursor. The native edge
||| and the lookup are both indexed by the same reached source state.
public export
record NativeAdvanceOrigin {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (actor : name)
  {initial, finalState : SystemState name key value world error} (trace : Transitions initial finalState)
  (component : Component key value world error)
  (remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) where
  constructor MkNativeAdvanceOrigin
  0 advanceBefore : SystemState name key value world error
  0 advanceAfter : SystemState name key value world error
  0 advanceRule : RuleTag
  0 advanceTagExact : advanceRule = expectedAdvanceTag remaining
  0 advanceCheck : checkedApplyAction @{ne} @{ke} (LAdvance actor) advanceBefore = Just (advanceRule, advanceAfter)
  0 advanceSite : OccursIn (Fired {before = advanceBefore} {afterState = advanceAfter} ne ke (LAdvance actor) advanceRule advanceCheck) trace
  0 originParent : Parent name
  0 originBit : Bool
  0 originTable : OwnedTable key value (componentProvisions component)
  0 originUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)
  0 originView : View name (dependencies (componentDependencies component))
  0 originLookup : lookupFiber @{ne} actor (registry advanceBefore) =
    Just (MkFiber component originParent originBit originTable (Reloading remaining originUndo originView))

export
0 embedAdvanceOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {from, to, start, end : SystemState name key value world error} -> {source : Transitions from to} -> {target : Transitions start end} ->
  {component : Component key value world error} ->
  {remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  ({p, q : SystemState name key value world error} -> (edge : Transition p q) -> OccursIn edge source -> OccursIn edge target) ->
  NativeAdvanceOrigin ne ke actor source component remaining -> NativeAdvanceOrigin ne ke actor target component remaining
embedAdvanceOrigin {ne} {ke} {actor} embed (MkNativeAdvanceOrigin before afterState rule expected checked appears parent bit table undo view found) =
  MkNativeAdvanceOrigin before afterState rule expected checked (embed (Fired ne ke (LAdvance actor) rule checked) appears) parent bit table undo view found

private
0 yieldTagExact : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {first, cut : SystemState name key value world error} -> {edge : Transition first cut} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (actual : L3R48NativeYield ne ke actor edge component view step rest undo) -> nativeTag actual = expectedAdvanceTag (step :: rest)
yieldTagExact {step} actual = case nativeDestination actual of
  Left (finish, tag, _) => trans tag (sym (cong (expectedAdvanceTag . (step ::)) finish))
  Right (_ ** _ ** (remainingExact, tag, _)) => trans tag (sym (cong (expectedAdvanceTag . (step ::)) remainingExact))

private
0 yieldAtEdge : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {first, cut, end : SystemState name key value world error} -> {edge : Transition first cut} -> {tail : Transitions cut end} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  L3R48NativeYield ne ke actor edge component view step rest undo ->
  NativeAdvanceOrigin ne ke actor (MoreTransitions edge tail) component (step :: rest)
yieldAtEdge {ne} {ke} {actor} {component} {first} {cut} {tail} {step} {rest} {undo} {view} actual =
  MkNativeAdvanceOrigin first cut (nativeTag actual) (yieldTagExact actual) (nativeChecked actual)
    (replace {p = \e => OccursIn (Fired ne ke (LAdvance actor) (nativeTag actual) (nativeChecked actual)) (MoreTransitions e tail)}
      (sym (nativeEdgeExact actual)) OccursHere)
    (nativeParent actual) (nativeBit actual) (nativeTable actual) undo view (nativeSource actual)

||| A final Active program owns a real occurrence at every nonempty suffix.
||| The search consumes physical frames as well as native yields; the suffix
||| evidence never invents a runtime edge.
export
0 nativeYieldAtSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {program, rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {prior, later : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  L3R48UndoSpine ne ke actor component view trace program prior later -> ReachableSuffix program (step :: rest) ->
  NativeAdvanceOrigin ne ke actor trace component (step :: rest)
nativeYieldAtSuffix (L3R48SpineFrame _ _ _ _ _ _ tail) position = embedAdvanceOrigin (\_, member => OccursLater member)
  (nativeYieldAtSuffix tail position)
nativeYieldAtSuffix (L3R48SpineYield _ _ _ _ _ actual tail) SuffixHere = yieldAtEdge actual
nativeYieldAtSuffix (L3R48SpineYield _ _ _ _ _ actual tail) (SuffixLater position) = embedAdvanceOrigin (\_, member => OccursLater member)
  (nativeYieldAtSuffix tail position)
nativeYieldAtSuffix (L3R48SpineEmptyFinish _ _ _ _ _ _ _ _ _) SuffixHere impossible
nativeYieldAtSuffix (L3R48SpineEmptyFinish _ _ _ _ _ _ _ _ _) (SuffixLater _) impossible
nativeYieldAtSuffix (L3R48SpineDone _ _ _ _ _ _ _ _) SuffixHere impossible
nativeYieldAtSuffix (L3R48SpineDone _ _ _ _ _ _ _ _) (SuffixLater _) impossible

||| Read back into the original whole trace, not just into the activation's
||| suffix. Physical prefixes and the checked Begin are skipped explicitly.
export
0 originalYieldAtSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {initial, end : SystemState name key value world error} -> {trace : Transitions initial end} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  L3R48OriginalUndo ne ke actor trace component parent bit table undo view ->
  ReachableSuffix (componentProgram component) (step :: rest) -> NativeAdvanceOrigin ne ke actor trace component (step :: rest)
originalYieldAtSuffix {name} {key} {world} {error} {value} {ne} {ke} {actor} {trace} {component} {step} {rest} original at =
  locate (nativeOpening original) (nativeYieldAtSuffix (originalUndoSpine original) at)
  where
    0 locate : (opening : LastOpeningResult name key world error value ne ke actor trace) ->
      NativeAdvanceOrigin ne ke actor (traceAfterLastOpening opening) component (step :: rest) ->
      NativeAdvanceOrigin ne ke actor trace component (step :: rest)
    locate (MkLastOpeningResult _ _ before edge afterState same _) inside =
      replace {p = \tape => NativeAdvanceOrigin ne ke actor tape component (step :: rest)} same
        (embedAdvanceOrigin (\_, member => occurrenceAppendRight before (MoreTransitions (beginTransition edge) afterState)
          (OccursLater member)) inside)

private
0 viewAgreementEmpty : {name, key : Type} -> {deps : List key} ->
  deps = [] -> (left, right : View name deps) -> left = right
viewAgreementEmpty Refl EmptyView EmptyView = Refl

private
0 nativeStageAtOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {initial, end : SystemState name key value world error} -> {trace : Transitions initial end} ->
  {component : Component key value world error} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (actual : NativeAdvanceOrigin ne ke actor trace component (step :: rest)) ->
  (stage : IteratorStage name key world error value actor trace ** stageDeclaredDependencies stage = dependencies (componentDependencies component))
nativeStageAtOrigin {ne} {ke} {actor} {component} {step} {rest}
  (MkNativeAdvanceOrigin before afterState rule expected checked occurs parent bit table undo view found) =
  (StageFromAdvance ne ke actor rule checked occurs (MkFiber component parent bit table (Reloading (step :: rest) undo view))
    found (step :: rest) undo view Refl step rest SuffixHere ** Refl)

||| Same component/program position is enough for the native iterator maps;
||| the actual original independent nonempty stage proves that both reached
||| committed views must be empty. No candidate foreign-outcome law is used.
export
0 originCursorPair : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {actor : name} ->
  {initial, end, start, finalState : SystemState name key value world error} ->
  (source : Transitions initial end) -> {target : Transitions start finalState} ->
  AlignedTransitions name key world error value ne ke source ->
  registryWellFormed @{ne} @{ke} initial = True -> bindings (registry initial) = [] ->
  TraceIndependent name key world error value ke source ->
  {component : Component key value world error} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (old : NativeAdvanceOrigin ne ke actor source component (step :: rest)) ->
  (new : NativeAdvanceOrigin ne ke actor target component (step :: rest)) ->
  AdvanceCursorPair ne actor (advanceBefore old) (advanceBefore new)
originCursorPair {name} {key} {world} {error} {value} ne ke {actor} source aligned wf empty independent {component} {step} {rest} old new =
  case nativeStageAtOrigin old of
    (stage ** exact) => pair old new (trans (sym exact) (independentStageHasNoDependencies ne ke source aligned wf empty independent stage))
  where
    0 pair : (a : NativeAdvanceOrigin ne ke actor source component (step :: rest)) ->
      (b : NativeAdvanceOrigin ne ke actor target component (step :: rest)) ->
      dependencies (componentDependencies component) = [] -> AdvanceCursorPair ne actor (advanceBefore a) (advanceBefore b)
    pair (MkNativeAdvanceOrigin l _ _ _ _ _ p bit table undo view found)
      (MkNativeAdvanceOrigin r _ _ _ _ _ q otherBit otherTable otherUndo otherView rightFound) noDeps =
      MkAdvanceCursorPair component p q bit otherBit table otherTable (step :: rest) undo otherUndo view found
        (replace {p = \committed => lookupFiber @{ne} actor (registry r) =
          Just (MkFiber component q otherBit otherTable (Reloading (step :: rest) otherUndo committed))}
          (viewAgreementEmpty noDeps otherView view) rightFound)

private
0 atEqualAdvanceTags : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {initial, end, beforeL, afterL, beforeR, afterR : SystemState name key value world error} ->
  {source : Transitions initial end} -> (tagL, tagR : RuleTag) -> tagL = tagR ->
  (ranL : checkedApplyAction @{ne} @{ke} (LAdvance actor) beforeL = Just (tagL, afterL)) ->
  (ranR : checkedApplyAction @{ne} @{ke} (LAdvance actor) beforeR = Just (tagR, afterR)) ->
  OccursIn (Fired {before = beforeL} {afterState = afterL} ne ke (LAdvance actor) tagL ranL) source -> AdvanceCursorPair ne actor beforeL beforeR ->
  OccurrenceCapital source (Fired {before = beforeR} {afterState = afterR} ne ke (LAdvance actor) tagR ranR)
atEqualAdvanceTags ne ke actor {beforeL} {afterL} tag tag Refl ranL ranR occurs cursor =
  MkOccurrenceCapital beforeL afterL (Fired ne ke (LAdvance actor) tag ranL) occurs
    (recheckedAdvanceReplay ne ke actor tag ranL ranR cursor)

||| Replay the authentic nonempty candidate cursor by the corresponding
||| native occurrence in the independent original. The result is not only
||| an evaluation at those states: all Eq. 54/55 generators are covered.
export
0 nativeYieldOriginCapital : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {actor : name} ->
  {initial, end, start, finalState : SystemState name key value world error} ->
  (source : Transitions initial end) -> {target : Transitions start finalState} ->
  AlignedTransitions name key world error value ne ke source ->
  registryWellFormed @{ne} @{ke} initial = True -> bindings (registry initial) = [] ->
  TraceIndependent name key world error value ke source ->
  {component : Component key value world error} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (old : NativeAdvanceOrigin ne ke actor source component (step :: rest)) ->
  (new : NativeAdvanceOrigin ne ke actor target component (step :: rest)) ->
  OccurrenceCapital source (Fired {before = advanceBefore new} {afterState = advanceAfter new} ne ke (LAdvance actor)
    (advanceRule new) (advanceCheck new))
nativeYieldOriginCapital ne ke {actor} source aligned wf empty independent old new =
  atEqualAdvanceTags ne ke actor (advanceRule old) (advanceRule new)
    (trans (advanceTagExact old) (sym (advanceTagExact new))) (advanceCheck old) (advanceCheck new) (advanceSite old)
    (originCursorPair ne ke source aligned wf empty independent old new)

||| Read the successful tag against the candidate's actual source lookup.
||| Closure fields are taken from the native edge, not copied from the old
||| execution. Cursor safety was checked by the licensed verifier.
export
0 checkedAdvanceOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {initial, end, before, afterState : SystemState name key value world error} -> {trace : Transitions initial end} ->
  (tag : RuleTag) -> (ran : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, afterState)) ->
  (site : OccursIn (Fired {before} {afterState} ne ke (LAdvance actor) tag ran) trace) ->
  cursorSafeLabel (the (Action name key value world error) (LAdvance actor)) tag = True ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  lookupFiber @{ne} actor (registry before) = Just (MkFiber component parent bit table (Reloading remaining undo view)) ->
  (origin : NativeAdvanceOrigin ne ke actor trace component remaining **
    Fired {before = advanceBefore origin} {afterState = advanceAfter origin} ne ke (LAdvance actor) (advanceRule origin) (advanceCheck origin)
    ~=~ Fired {before} {afterState} ne ke (LAdvance actor) tag ran)
checkedAdvanceOrigin {name} {key} {world} {error} {value} ne ke actor {before} {afterState} tag ran site safe component parent bit table undo view remaining found =
  (MkNativeAdvanceOrigin before afterState tag actual ran site parent bit table undo view found ** Refl)
  where
    0 forbids : Either (tag = LRaiseTag) (tag = LDivertTag) -> Void
    forbids (Left failure) = absurd (trans (sym (cong (cursorSafeLabel (the (Action name key value world error) (LAdvance actor))) failure)) safe)
    forbids (Right divert) = absurd (trans (sym (cong (cursorSafeLabel (the (Action name key value world error) (LAdvance actor))) divert)) safe)

    0 actual : tag = expectedAdvanceTag remaining
    actual = case advanceRead (l3r48ReadCheckedAdvance ne ke actor before afterState tag component parent bit table undo view remaining found ran) of
      Left (bad, _) => void (forbids bad)
      Right (Left (emptyProgram, finishes, _)) => trans finishes (sym (cong expectedAdvanceTag emptyProgram))
      Right (Right (step ** rest ** _ ** (remainingExact, Left (finish, finishes, _)))) =>
        trans finishes (sym (cong expectedAdvanceTag (trans remainingExact (cong (step ::) finish))))
      Right (Right (step ** rest ** _ ** (remainingExact, Right (_ ** _ ** (next, iterates, _))))) =>
        trans iterates (sym (cong expectedAdvanceTag (trans remainingExact (cong (step ::) next))))

||| Consume the candidate's actual nonempty cursor and the independent
||| original's actual open spine. No oracle selecting the original step is
||| needed: the literal suffix selects its exact native program position.
export
0 nativeSupportedAdvanceCapital : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {initial, end, start, finalState, before, afterState : SystemState name key value world error} ->
  (source : Transitions initial end) -> {target : Transitions start finalState} ->
  AlignedTransitions name key world error value ne ke source ->
  registryWellFormed @{ne} @{ke} initial = True -> bindings (registry initial) = [] ->
  TraceIndependent name key world error value ke source ->
  {component : Component key value world error} -> {oldParent : Parent name} -> {oldBit : Bool} ->
  {oldTable : OwnedTable key value (componentProvisions component)} ->
  {oldUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {oldView : View name (dependencies (componentDependencies component))} ->
  L3R48OriginalUndo ne ke actor source component oldParent oldBit oldTable oldUndo oldView ->
  (tag : RuleTag) -> (ran : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, afterState)) ->
  OccursIn (Fired {before} {afterState} ne ke (LAdvance actor) tag ran) target ->
  cursorSafeLabel (the (Action name key value world error) (LAdvance actor)) tag = True ->
  (parent : Parent name) -> (bit : Bool) -> (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (found : lookupFiber @{ne} actor (registry before) = Just (MkFiber component parent bit table (Reloading (step :: rest) undo view))) ->
  LiteralCursors ne before -> OccurrenceCapital source (Fired {before} {afterState} ne ke (LAdvance actor) tag ran)
nativeSupportedAdvanceCapital ne ke actor source aligned wf empty independent {component} original tag ran site safe parent bit table undo view step rest found cursors =
  case checkedAdvanceOrigin ne ke actor tag ran site safe component parent bit table undo view (step :: rest) found of
    (candidate ** Refl) => nativeYieldOriginCapital ne ke source aligned wf empty independent
      (originalYieldAtSuffix original (literalSuffix (cursors actor (MkFiber component parent bit table (Reloading (step :: rest) undo view)) found))) candidate

private
0 emptySpineOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {prior, later : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (parent : Parent name) -> (bit : Bool) -> (table : OwnedTable key value (componentProvisions component)) ->
  L3R48UndoSpine ne ke actor component view trace [] prior later -> AlignedTransitions name key world error value ne ke trace ->
  lookupFiber @{ne} actor (registry first) = Just (MkFiber component parent bit table (Reloading [] prior view)) ->
  NativeAdvanceOrigin ne ke actor trace component []
emptySpineOrigin {ne} {ke} {actor} parent bit table (L3R48SpineFrame _ _ _ _ _ role rest)
  (AlignedStep action tag checked _ aligned) found = case emptyFrameLookup ne ke actor parent bit table action tag checked role found of
    (nextBit ** ready) => embedAdvanceOrigin (\_, member => OccursLater member) (emptySpineOrigin parent nextBit table rest aligned ready)
emptySpineOrigin {first} {prior} {view} parent bit table (L3R48SpineEmptyFinish _ _ _ _ _ {middle} checked _ _ _) _ found =
  MkNativeAdvanceOrigin first middle LFinishTag Refl checked OccursHere parent bit table prior view found
emptySpineOrigin parent bit table (L3R48SpineDone _ _ _ _ _ _ active _) _ waiting =
  void (disjoint (justInjective (trans (sym waiting) active)) Refl Refl)
  where
    0 disjoint : {a, b : Fiber name key value world error} -> a = b ->
      isActive (fiberLifecycle a) = False -> isActive (fiberLifecycle b) = True -> Void
    disjoint Refl no yes = absurd (trans (sym no) yes)

||| Read the checked empty-program finish. Zero callback effects do not
||| permit dropping either the real Begin or the terminal marker.
export
0 originalEmptyAdvanceOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {initial, end : SystemState name key value world error} -> {trace : Transitions initial end} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  L3R48OriginalUndo ne ke actor trace component parent bit table undo view -> componentProgram component = [] ->
  NativeAdvanceOrigin ne ke actor trace component []
originalEmptyAdvanceOrigin {name} {key} {world} {error} {value} {ne} {ke} {actor} {trace} {component} {parent} {undo} {view} original empty =
  locate (nativeOpening original) (nativeSeedTable original)
    (replace {p = \program => lookupFiber @{ne} actor (registry (openingStart (nativeOpening original))) =
      Just (MkFiber component parent False (nativeSeedTable original) (Reloading program id view))} empty (nativeOpeningLookup original))
    (replace {p = \program => L3R48UndoSpine ne ke actor component view (traceAfterLastOpening (nativeOpening original)) program id undo}
      empty (originalUndoSpine original))
  where
    0 locate : (opening : LastOpeningResult name key world error value ne ke actor trace) ->
      (seed : OwnedTable key value (componentProvisions component)) ->
      lookupFiber @{ne} actor (registry (openingStart opening)) = Just (MkFiber component parent False seed (Reloading [] id view)) ->
      L3R48UndoSpine ne ke actor component view (traceAfterLastOpening opening) [] id undo ->
      NativeAdvanceOrigin ne ke actor trace component []
    locate (MkLastOpeningResult _ _ before edge afterState same installed) seed ready spine =
      replace {p = \tape => NativeAdvanceOrigin ne ke actor tape component []} same
        (embedAdvanceOrigin (\_, member => occurrenceAppendRight before (MoreTransitions (beginTransition edge) afterState)
          (OccursLater member)) (emptySpineOrigin parent False seed spine (installedAlignment installed) ready))

private
0 emptyCursor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {component : Component key value world error} ->
  (old : NativeAdvanceOrigin ne ke actor trace component []) -> EmptyAdvanceCursor ne actor (advanceBefore old)
emptyCursor {component} (MkNativeAdvanceOrigin _ _ _ _ _ _ parent bit table undo view found) =
  MkEmptyAdvanceCursor component parent bit table undo view found

private
0 atExpectedEmptyTags : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {initial, end, beforeL, afterL, beforeR, afterR : SystemState name key value world error} ->
  {source : Transitions initial end} -> (tagL, tagR : RuleTag) -> tagL = LFinishTag -> tagR = LFinishTag ->
  (ranL : checkedApplyAction @{ne} @{ke} (LAdvance actor) beforeL = Just (tagL, afterL)) ->
  (ranR : checkedApplyAction @{ne} @{ke} (LAdvance actor) beforeR = Just (tagR, afterR)) ->
  OccursIn (Fired {before = beforeL} {afterState = afterL} ne ke (LAdvance actor) tagL ranL) source ->
  EmptyAdvanceCursor ne actor beforeL -> EmptyAdvanceCursor ne actor beforeR ->
  OccurrenceCapital source (Fired {before = beforeR} {afterState = afterR} ne ke (LAdvance actor) tagR ranR)
atExpectedEmptyTags ne ke actor {beforeL} {afterL} LFinishTag LFinishTag Refl Refl ranL ranR occurs left right =
  MkOccurrenceCapital beforeL afterL (Fired ne ke (LAdvance actor) LFinishTag ranL) occurs
    (recheckedEmptyFinishReplay ne ke actor ranL ranR left right)

||| Empty Finish replays as identity, unlike a nonempty iterator. In
||| particular, a valid empty-program episode may declare dependencies.
export
0 nativeEmptyOriginCapital : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {actor : name} ->
  {initial, end, start, finalState : SystemState name key value world error} ->
  {source : Transitions initial end} -> {target : Transitions start finalState} ->
  {component : Component key value world error} ->
  (old : NativeAdvanceOrigin ne ke actor source component []) ->
  (new : NativeAdvanceOrigin ne ke actor target component []) ->
  OccurrenceCapital source (Fired {before = advanceBefore new} {afterState = advanceAfter new} ne ke (LAdvance actor)
    (advanceRule new) (advanceCheck new))
nativeEmptyOriginCapital ne ke {actor} old new = atExpectedEmptyTags ne ke actor
  (advanceRule old) (advanceRule new) (advanceTagExact old) (advanceTagExact new) (advanceCheck old) (advanceCheck new) (advanceSite old)
  (emptyCursor old) (emptyCursor new)

public export
record ReloadingAt {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (actor : name) (before : SystemState name key value world error) where
  constructor MkReloadingAt
  0 reloadingComponent : Component key value world error
  0 reloadingParent : Parent name
  0 reloadingBit : Bool
  0 reloadingTable : OwnedTable key value (componentProvisions reloadingComponent)
  0 reloadingProgram : List (StepEffect key value world error (dependencies (componentDependencies reloadingComponent)) (componentProvisions reloadingComponent))
  0 reloadingUndo : LocalState key value world (componentProvisions reloadingComponent) -> LocalState key value world (componentProvisions reloadingComponent)
  0 reloadingView : View name (dependencies (componentDependencies reloadingComponent))
  0 reloadingFound : lookupFiber @{ne} actor (registry before) =
    Just (MkFiber reloadingComponent reloadingParent reloadingBit reloadingTable (Reloading reloadingProgram reloadingUndo reloadingView))

||| Native evaluator inversion: any checked advance has a real Reloading
||| source, independently of whether that source will succeed or divert.
export
0 readAdvanceSource : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {before, afterState : SystemState name key value world error} -> (tag : RuleTag) ->
  checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, afterState) -> ReloadingAt ne actor before
readAdvanceSource {name} {key} {world} {error} {value} ne ke actor {before} {afterState} tag checked =
  read (lookupFiber @{ne} actor (registry before)) Refl
  where
    0 reject : applyAction @{ne} @{ke} (LAdvance actor) before = Nothing -> ReloadingAt ne actor before
    reject absent = void (nothingIsNotJust (trans (sym absent) (checkedActionProjects ne ke (LAdvance actor) before afterState tag checked)))

    0 read : (seen : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry before) = seen -> ReloadingAt ne actor before
    read Nothing found = reject (rewrite found in Refl)
    read (Just (MkFiber _ _ _ _ (Inactive _))) found = reject (rewrite found in Refl)
    read (Just (MkFiber _ _ _ _ (Active _ _))) found = reject (rewrite found in Refl)
    read (Just (MkFiber _ _ _ _ (Unloading _ _ _))) found = reject (rewrite found in Refl)
    read (Just (MkFiber c p bit table (Reloading remaining undo view))) found = MkReloadingAt c p bit table remaining undo view found
