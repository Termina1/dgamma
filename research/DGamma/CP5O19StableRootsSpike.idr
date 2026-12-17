module DGamma.CP5O19StableRootsSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.CP5O19AttachedPairsSpike
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Singleton
import Decidable.Equality

%default total
%unbound_implicits off

||| Full external word including native source-sensitive Retire and Remove.
||| Every skipped step comes with its own exclusion on the same dictionary.
public export
data StableRootTape :
  {name, key, world, error : Type} -> {value : key -> Type} -> (nameEq : DecEq name) ->
  {first, last : SystemState name key value world error} ->
  Transitions first last -> List (Action name key value world error) -> Type where
  TapeEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {state : SystemState name key value world error} ->
    StableRootTape nameEq (NoTransitions {state}) []
  TapeInternal : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {before, middle, last : SystemState name key value world error} ->
    {word : List (Action name key value world error)} ->
    (step : Transition before middle) -> (rest : Transitions middle last) ->
    (0 excluded : Not (RootOrchestrationStep nameEq step)) -> StableRootTape nameEq rest word ->
    StableRootTape nameEq (MoreTransitions step rest) word
  TapeExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {before, middle, last : SystemState name key value world error} ->
    {word : List (Action name key value world error)} ->
    (step : Transition before middle) -> (rest : Transitions middle last) ->
    (0 root : RootOrchestrationStep nameEq step) -> StableRootTape nameEq rest word ->
    StableRootTape nameEq (MoreTransitions step rest) (transitionAction step :: word)

export
0 freeTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> NoRootOrchestration nameEq trace -> StableRootTape nameEq trace []
freeTape NoRootOrchestrationEnd = TapeEnd
freeTape (NoRootOrchestrationStep step rest excluded tail) = TapeInternal step rest excluded (freeTape tail)

export
appendRootTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, middle, last : SystemState name key value world error} ->
  {left : Transitions first middle} -> (right : Transitions middle last) ->
  {xs, ys : List (Action name key value world error)} ->
  StableRootTape nameEq left xs -> StableRootTape nameEq right ys ->
  StableRootTape nameEq (appendTransitions left right) (xs ++ ys)
appendRootTape right TapeEnd suffix = suffix
appendRootTape right (TapeInternal step rest excluded tail) suffix =
  TapeInternal step (appendTransitions rest right) excluded (appendRootTape right tail suffix)
appendRootTape right (TapeExternal step rest root tail) suffix =
  TapeExternal step (appendTransitions rest right) root (appendRootTape right tail suffix)

||| Every edge of the real ordered forced tail contributes to the word,
||| including controls with actual Root lookups at their checked sources.
export
0 forcedRootTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, coreEnd, before, last : SystemState name key value world error} ->
  {core : Transitions first coreEnd} -> {roots : List name} -> {bundle : Transitions before last} ->
  OrderedForcedRootBundle nameEq actor core roots bundle ->
  (word : List (Action name key value world error) ** StableRootTape nameEq bundle word)
forcedRootTape ForcedBundleEnd = ([] ** TapeEnd)
forcedRootTape (ForcedBundleInsert root component step rest exact reason tail) =
  case forcedRootTape tail of
    (word ** tape) => (transitionAction step :: word ** TapeExternal step rest (RootInsertStep exact) tape)
forcedRootTape (ForcedBundleRetire root fiber step rest prior found parent exact tail) =
  case forcedRootTape tail of
    (word ** tape) => (transitionAction step :: word ** TapeExternal step rest (RootRetireStep fiber found parent exact) tape)
forcedRootTape (ForcedBundleRemove root fiber step rest prior found parent exact tail) =
  case forcedRootTape tail of
    (word ** tape) => (transitionAction step :: word ** TapeExternal step rest (RootRemoveStep fiber found parent exact) tape)

||| Core-only is not guessed from a tag: the checked Core grammar excludes
||| roots, including own-child Retire/Remove at their real lookup states.
export
0 grammarRootTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} -> {first, last : SystemState name key value world error} ->
  {body : Transitions first last} -> ActorLifecycleOnly nameEq actor body ->
  (word : List (Action name key value world error) ** StableRootTape nameEq body word)
grammarRootTape (ActorWithoutForcedRoots core grammar) = ([] ** freeTape (o19ExpandedCoreNoRoot grammar))
grammarRootTape (ActorWithForcedRoots core grammar bundle forced) =
  case forcedRootTape forced of
    (word ** tape) => (word ** appendRootTape bundle (freeTape (o19ExpandedCoreNoRoot grammar)) tape)

export
0 noRootsFromTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> StableRootTape nameEq trace [] -> NoRootOrchestration nameEq trace
noRootsFromTape TapeEnd = NoRootOrchestrationEnd
noRootsFromTape (TapeInternal step rest excluded tail) = NoRootOrchestrationStep step rest excluded (noRootsFromTape tail)

||| The first external head has physically owned prefix, step and suffix.
||| Its ordinal is the length of that prefix, not an arbitrary number.
public export
record StableFirstRoot
  (name, key, world, error : Type) (value : key -> Type) (nameEq : DecEq name)
  {first, last : SystemState name key value world error}
  (body : Transitions first last) (action : Action name key value world error) where
  constructor MkStableFirstRoot
  rootLocation : LocatedActionOccurrence action body
  0 rootLocatedExternal : RootOrchestrationStep nameEq (locatedTransition rootLocation)
  0 rootPrecedingInternal : NoRootOrchestration nameEq (beforeActionOccurrence rootLocation)

export
firstRootFromTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, last : SystemState name key value world error} ->
  {body : Transitions first last} -> {action : Action name key value world error} ->
  {word : List (Action name key value world error)} ->
  StableRootTape nameEq body (action :: word) -> StableFirstRoot name key world error value nameEq body action
firstRootFromTape (TapeExternal {before} {middle} step rest root tail) =
  MkStableFirstRoot (MkLocatedActionOccurrence before middle NoTransitions step rest Refl Refl) root NoRootOrchestrationEnd
firstRootFromTape (TapeInternal {before} step rest excluded tail) =
  case firstRootFromTape tail of
    MkStableFirstRoot (MkLocatedActionOccurrence source target earlier head suffix label split) external internal =>
      MkStableFirstRoot (MkLocatedActionOccurrence source target (MoreTransitions step earlier) head suffix label
        (cong (MoreTransitions step) split)) external (NoRootOrchestrationStep step earlier excluded internal)

||| A root witness comes only from the actual source cell of the native edge.
public export
data StableRootCell : {name, key, world, error : Type} -> {value : key -> Type} ->
  Maybe (Fiber name key value world error) -> Type where
  SeenRootCell : {name, key, world, error : Type} -> {value : key -> Type} ->
    {slot : Maybe (Fiber name key value world error)} ->
    (fiber : Fiber name key value world error) -> (0 found : slot = Just fiber) ->
    (0 parent : fiberParent fiber = Root) -> StableRootCell slot
  SeenNoRootCell : {name, key, world, error : Type} -> {value : key -> Type} ->
    {slot : Maybe (Fiber name key value world error)} ->
    (0 exclude : (fiber : Fiber name key value world error) -> slot = Just fiber -> fiberParent fiber = Root -> Void) ->
    StableRootCell slot

stableCellAtParent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (fiber : Fiber name key value world error) -> (seen : Parent name) ->
  (0 same : fiberParent fiber = seen) -> StableRootCell (Just fiber)
stableCellAtParent fiber Root same = SeenRootCell fiber Refl same
stableCellAtParent fiber (ChildOf actor) same = SeenNoRootCell (\other, found, root =>
  case trans (sym same) (trans (cong fiberParent (justInjective found)) root) of Refl impossible)

observeStableCell : {name, key, world, error : Type} -> {value : key -> Type} ->
  (slot : Maybe (Fiber name key value world error)) -> StableRootCell slot
observeStableCell Nothing = SeenNoRootCell (\fiber, found, parent => case found of Refl impossible)
observeStableCell (Just fiber) = stableCellAtParent fiber (fiberParent fiber) Refl

public export
data StableRootDecision : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {before, afterState : SystemState name key value world error} ->
  Transition before afterState -> Type where
  NativeRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {before, afterState : SystemState name key value world error} ->
    {step : Transition before afterState} ->
    (0 root : RootOrchestrationStep nameEq step) -> StableRootDecision nameEq step
  NativeInternal : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {before, afterState : SystemState name key value world error} ->
    {step : Transition before afterState} ->
    (0 exclude : Not (RootOrchestrationStep nameEq step)) -> StableRootDecision nameEq step

classifyStableRetire : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (before : SystemState name key value world error) ->
  {afterState : SystemState name key value world error} ->
  (step : Transition before afterState) -> (actor : name) ->
  (0 exact : transitionAction step = ORetire actor) -> StableRootDecision nameEq step
classifyStableRetire nameEq before step actor exact = case observeStableCell (lookupFiber @{nameEq} actor (registry before)) of
  SeenRootCell fiber found root => NativeRoot (RootRetireStep fiber found root exact)
  SeenNoRootCell exclude => NativeInternal (\native => case native of
    RootInsertStep wrong => case trans (sym exact) wrong of Refl impossible
    RootRemoveStep fiber found root wrong => case trans (sym exact) wrong of Refl impossible
    RootRetireStep fiber found root same => case trans (sym exact) same of
      Refl => exclude fiber found root)

classifyStableRemove : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (before : SystemState name key value world error) ->
  {afterState : SystemState name key value world error} ->
  (step : Transition before afterState) -> (actor : name) ->
  (0 exact : transitionAction step = ORemove actor) -> StableRootDecision nameEq step
classifyStableRemove nameEq before step actor exact = case observeStableCell (lookupFiber @{nameEq} actor (registry before)) of
  SeenRootCell fiber found root => NativeRoot (RootRemoveStep fiber found root exact)
  SeenNoRootCell exclude => NativeInternal (\native => case native of
    RootInsertStep wrong => case trans (sym exact) wrong of Refl impossible
    RootRetireStep fiber found root wrong => case trans (sym exact) wrong of Refl impossible
    RootRemoveStep fiber found root same => case trans (sym exact) same of
      Refl => exclude fiber found root)

nativeLifecycleInternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {before, afterState : SystemState name key value world error} ->
  {step : Transition before afterState} ->
  (0 life : isLifecycleAction (transitionAction step) = True) -> StableRootDecision nameEq step
nativeLifecycleInternal life = NativeInternal (\root =>
  absurd (trans (sym life) (o19AttachedRootNonLifecycle root)))

export
classifyStableStep : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (before : SystemState name key value world error) ->
  {afterState : SystemState name key value world error} ->
  (step : Transition before afterState) -> StableRootDecision nameEq step
classifyStableStep nameEq before step@(Fired _ _ (OInsert actor Root component) _ _) = NativeRoot (RootInsertStep Refl)
classifyStableStep nameEq before step@(Fired _ _ (OInsert actor (ChildOf parent) component) _ _) =
  NativeInternal (\root => case root of
    RootInsertStep wrong => case wrong of Refl impossible
    RootRetireStep _ _ _ wrong => case wrong of Refl impossible
    RootRemoveStep _ _ _ wrong => case wrong of Refl impossible)
classifyStableStep nameEq before step@(Fired _ _ (ORetire actor) _ _) = classifyStableRetire nameEq before step actor Refl
classifyStableStep nameEq before step@(Fired _ _ (ORemove actor) _ _) = classifyStableRemove nameEq before step actor Refl
classifyStableStep nameEq before step@(Fired _ _ (LBegin _) _ _) = nativeLifecycleInternal {step} {nameEq} Refl
classifyStableStep nameEq before step@(Fired _ _ (LAdvance _) _ _) = nativeLifecycleInternal {step} {nameEq} Refl
classifyStableStep nameEq before step@(Fired _ _ (LDivert _) _ _) = nativeLifecycleInternal {step} {nameEq} Refl
classifyStableStep nameEq before step@(Fired _ _ (LLeave _) _ _) = nativeLifecycleInternal {step} {nameEq} Refl
classifyStableStep nameEq before step@(Fired _ _ (LUnload _) _ _) = nativeLifecycleInternal {step} {nameEq} Refl

recoverCheckedNext : {a : Type} -> {0 expected : a} -> (seen : Maybe a) ->
  (0 checked : seen = Just expected) -> Singleton expected
recoverCheckedNext Nothing checked = void (case checked of Refl impossible)
recoverCheckedNext (Just actual) checked = reindex (justInjective checked) (Val actual)

||| Runtime projection of any checked tape, with actual before-state lookup
||| at every edge. The native checker is re-evaluated to recover erased cuts.
export
nativeStableRootTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (source : SystemState name key value world error) ->
  {last : SystemState name key value world error} -> (body : Transitions source last) ->
  (word : List (Action name key value world error) ** StableRootTape nameEq body word)
nativeStableRootTape nameEq source NoTransitions = ([] ** TapeEnd)
nativeStableRootTape nameEq source (MoreTransitions (Fired ownedName ownedKey action tag fires) rest) =
  case recoverCheckedNext (checkedApplyAction @{ownedName} @{ownedKey} action source) fires of
    Val (_, nextState) => case nativeStableRootTape nameEq nextState rest of
      (word ** tail) => case classifyStableStep nameEq source (Fired ownedName ownedKey action tag fires) of
        NativeInternal exclude => (word ** TapeInternal (Fired ownedName ownedKey action tag fires) rest exclude tail)
        NativeRoot root => (action :: word ** TapeExternal (Fired ownedName ownedKey action tag fires) rest root tail)

public export
hasExternalWord : {a : Type} -> List a -> Bool
hasExternalWord [] = False
hasExternalWord (_ :: _) = True

export
0 freeMarkOwnsNativeExclusion : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, last : SystemState name key value world error} ->
  {body : Transitions first last} -> (word : List (Action name key value world error)) ->
  (0 tape : StableRootTape nameEq body word) ->
  (0 free : hasExternalWord word = False) -> NoRootOrchestration nameEq body
freeMarkOwnsNativeExclusion [] tape free = noRootsFromTape tape
freeMarkOwnsNativeExclusion (_ :: _) tape free = absurd free

||| Decode the list scheduler's selected allowance on these exact tapes.
||| No proof of local safety or native replay is obtained here.
export
0 selectedTapePermit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {leftFirst, leftLast, rightFirst, rightLast : SystemState name key value world error} ->
  {left : Transitions leftFirst leftLast} -> {right : Transitions rightFirst rightLast} ->
  (leftWord, rightWord : List (Action name key value world error)) ->
  StableRootTape nameEq left leftWord -> StableRootTape nameEq right rightWord ->
  Either (hasExternalWord leftWord = False) (hasExternalWord rightWord = False) ->
  O19AtMostOneExternalBlock nameEq left right
selectedTapePermit leftWord rightWord left right (Left free) = Left (freeMarkOwnsNativeExclusion leftWord left free)
selectedTapePermit leftWord rightWord left right (Right free) = Right (freeMarkOwnsNativeExclusion rightWord right free)

||| The requested actor and its actual block came from the native owner, not
||| from the action's (usually different) root name.
export
nativeBlockRootTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor trace) ->
  (word : List (Action name key value world error) ** StableRootTape nameEq (blockBody block) word)
nativeBlockRootTape {nameEq} block = nativeStableRootTape nameEq (blockStart block) (blockBody block)

nativeMarkByDecision : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {order : List name} ->
  (Elem actor order -> LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor trace) ->
  Dec (Elem actor order) -> Bool
nativeMarkByDecision locate (No absent) = False
nativeMarkByDecision locate (Yes member) = hasExternalWord (fst (nativeBlockRootTape (locate member)))

||| Build an executable bearing map for a native actor order. The dependent
||| word is scanned on the precise block returned by the owning decomposition.
export
nativeBlockMarked : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (order : List name) ->
  ((actor : name) -> Elem actor order -> LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor trace) ->
  name -> Bool
nativeBlockMarked {nameEq} order locate actor = nativeMarkByDecision (locate actor) (isElem @{nameEq} actor order)

0 observedNativeMarkCorrect : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {order : List name} -> (0 unique : UniqueActors order) ->
  (locate : Elem actor order -> LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor trace) ->
  (expected : Elem actor order) -> (seen : Dec (Elem actor order)) ->
  nativeMarkByDecision locate seen = hasExternalWord (fst (nativeBlockRootTape (locate expected)))
observedNativeMarkCorrect unique locate expected (No absent) = void (absent expected)
observedNativeMarkCorrect unique locate expected (Yes found) =
  cong (\pos => hasExternalWord (fst (nativeBlockRootTape (locate pos)))) (uniqueActorMember unique found expected)

export
0 nativeBlockMarkCorrect : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (order : List name) -> (0 unique : UniqueActors order) ->
  (locate : (actor : name) -> Elem actor order -> LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor trace) ->
  (actor : name) -> (member : Elem actor order) ->
  nativeBlockMarked order locate actor = hasExternalWord (fst (nativeBlockRootTape (locate actor member)))
nativeBlockMarkCorrect {nameEq} order unique locate actor member =
  observedNativeMarkCorrect unique (locate actor) member (isElem @{nameEq} actor order)
