module DGamma.CP5CanonicalLifecycleDecode

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalEpisodeRoster
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.CP5L3R48CheckedRetireLookup
import DGamma.CP5L3R48ClassifyInstalledAction
import DGamma.CP5L3R48InstalledAction
import DGamma.CP5L3R48LeaveUnloads
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield

import DGamma.CP5L3R48NoUnloadingSuffix
import DGamma.CP5L3R48OpeningSeed
import DGamma.CP5L3R48ReadUndoSpine
import DGamma.CP5L3R48UndoSpine
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65ReadActiveRow

import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

public export
ownedLifecycle : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> name -> Action name key value world error -> Bool
ownedLifecycle ne actor action = if isLifecycleAction action then same (decEq @{ne} actor (actionOwner action)) else False
  where
    same : {x, y : name} -> Dec (x = y) -> Bool
    same (Yes _) = True
    same (No _) = False

public export
0 ownedLifecycleWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> {first, end : SystemState name key value world error} ->
  Transitions first end -> List (Action name key value world error)
ownedLifecycleWord ne actor NoTransitions = []
ownedLifecycleWord ne actor (MoreTransitions step rest) =
  if ownedLifecycle ne actor (transitionAction step) then transitionAction step :: ownedLifecycleWord ne actor rest
  else ownedLifecycleWord ne actor rest

private
0 ownLifecycleNo : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (action : Action name key value world error) ->
  (isLifecycleAction action = True -> Not (actor = actionOwner action)) -> ownedLifecycle ne actor action = False
ownLifecycleNo ne actor action absent = choose (isLifecycleAction action) Refl (decEq @{ne} actor (actionOwner action)) Refl
  where
    0 choose : (seen : Bool) -> isLifecycleAction action = seen ->
      (found : Dec (actor = actionOwner action)) -> decEq @{ne} actor (actionOwner action) = found ->
      ownedLifecycle ne actor action = False
    choose False same _ _ = rewrite same in Refl
    choose True same (No _) exact = rewrite same in rewrite exact in Refl
    choose True same (Yes exact) _ = void (absent same exact)

private
0 ownLifecycleYes : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (action : Action name key value world error) ->
  isLifecycleAction action = True -> actionOwner action = actor -> ownedLifecycle ne actor action = True
ownLifecycleYes ne actor action life same = choose (decEq @{ne} actor (actionOwner action)) Refl
  where
    0 choose : (found : Dec (actor = actionOwner action)) -> decEq @{ne} actor (actionOwner action) = found ->
      ownedLifecycle ne actor action = True
    choose (No distinct) _ = void (distinct (sym same))
    choose (Yes _) observed = rewrite life in rewrite observed in Refl

private
0 ownerEquation : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut : SystemState name key value world error} -> (edge : Transition first cut) ->
  transitionActor edge = actionOwner (transitionAction edge)
ownerEquation (Fired _ _ (OInsert n _ _) _ _) = Refl
ownerEquation (Fired _ _ (ORetire n) _ _) = Refl
ownerEquation (Fired _ _ (ORemove n) _ _) = Refl
ownerEquation (Fired _ _ (LBegin n) _ _) = Refl
ownerEquation (Fired _ _ (LAdvance n) _ _) = Refl
ownerEquation (Fired _ _ (LDivert n) _ _) = Refl
ownerEquation (Fired _ _ (LLeave n) _ _) = Refl
ownerEquation (Fired _ _ (LUnload n) _ _) = Refl

export
0 noOwnedLifecycle : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> NoLifecycleBy actor trace -> ownedLifecycleWord ne actor trace = []
noOwnedLifecycle ne actor NoLifecycleByEnd = Refl
noOwnedLifecycle ne actor (NoLifecycleByStep edge rest unrelated later) =
  rewrite ownLifecycleNo ne actor (transitionAction edge) (\life, same =>
    unrelated life (trans (ownerEquation edge) (sym same))) in noOwnedLifecycle ne actor later

private
0 ownedLifecycleAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> {first, cut, end : SystemState name key value world error} ->
  (before : Transitions first cut) -> (after : Transitions cut end) ->
  ownedLifecycleWord ne actor (appendTransitions before after) = ownedLifecycleWord ne actor before ++ ownedLifecycleWord ne actor after
ownedLifecycleAppend ne actor NoTransitions after = Refl
ownedLifecycleAppend ne actor (MoreTransitions edge rest) after with (ownedLifecycle ne actor (transitionAction edge))
  ownedLifecycleAppend ne actor (MoreTransitions edge rest) after | False = ownedLifecycleAppend ne actor rest after
  ownedLifecycleAppend ne actor (MoreTransitions edge rest) after | True =
    cong (transitionAction edge ::) (ownedLifecycleAppend ne actor rest after)

private
0 checkedMissing : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (before, afterState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  applyAction @{ne} @{ke} action before = Nothing -> checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState) -> Void
checkedMissing ne ke before afterState action tag absent checked =
  nothingIsNotJust (trans (sym absent) (checkedActionProjects ne ke action before afterState tag checked))

||| Once the surviving activation commits, no own lifecycle command can
||| occur on its installed path to an Active endpoint.
private
0 activeLifecycleEmpty : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {first, end : SystemState name key value world error} -> {tape : Transitions first end} ->
  InstalledTrace name key world error value ne ke actor tape ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  lookupFiber @{ne} actor (registry first) = Just (MkFiber component parent bit table (Active undo view)) ->
  (finalFiber : Fiber name key value world error) ->
  lookupFiber @{ne} actor (registry end) = Just finalFiber -> isActive (fiberLifecycle finalFiber) = True ->
  ownedLifecycleWord ne actor tape = []
activeLifecycleEmpty ne ke actor (InstalledEnd _) component parent bit table undo view found finalFiber endpoint active = Refl
activeLifecycleEmpty ne ke actor (InstalledStep {first} {middle} action tag checked _ source later)
    component parent bit table undo view found finalFiber endpoint active =
  case l3r48ClassifyInstalledAction ne ke actor first middle action tag checked source (installedTraceStart later) of
    L3R48Foreign distinct => rewrite ownLifecycleNo ne actor action (\_ => distinct) in
      activeLifecycleEmpty ne ke actor later component parent bit table undo view
        (trans (l3r48CheckedForeignLookup ne ke actor first middle action tag checked distinct) found) finalFiber endpoint active
    L3R48Retire => activeLifecycleEmpty ne ke actor later component parent True table undo view
      (l3r48CheckedRetireLookup ne ke actor first middle tag (MkFiber component parent bit table (Active undo view)) found checked)
      finalFiber endpoint active
    L3R48Advance => void (checkedMissing ne ke first middle (LAdvance actor) tag (rewrite found in Refl) checked)
    L3R48Divert => void (checkedMissing ne ke first middle (LDivert actor) tag (rewrite found in Refl) checked)
    L3R48Leave => void (l3r48NoUnloadingSuffix ne ke actor later finalFiber endpoint active
      (l3r48LeaveUnloads ne ke actor first middle tag checked))

private
0 frameNotOwnLifecycle : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (action : Action name key value world error) ->
  Either (Not (actor = actionOwner action)) (action = ORetire actor) -> ownedLifecycle ne actor action = False
frameNotOwnLifecycle ne actor action (Left distinct) = ownLifecycleNo ne actor action (\_ => distinct)
frameNotOwnLifecycle ne actor action (Right same) = rewrite same in Refl

private
reloadWord : {name, key, world, error : Type} -> {value : key -> Type} -> {stage : Type} ->
  name -> List stage -> List (Action name key value world error)
reloadWord actor [] = [LAdvance actor]
reloadWord actor (step :: rest) = LAdvance actor :: yieldWord actor rest

private
0 reloadFrameLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {first, cut : SystemState name key value world error} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {program : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (parent : Parent name) -> (bit : Bool) -> (table : OwnedTable key value (componentProvisions component)) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{ne} @{ke} action first = Just (tag, cut) ->
  Either (Not (actor = actionOwner action)) (action = ORetire actor) ->
  lookupFiber @{ne} actor (registry first) = Just (MkFiber component parent bit table (Reloading program undo view)) ->
  (nextBit : Bool ** lookupFiber @{ne} actor (registry cut) = Just (MkFiber component parent nextBit table (Reloading program undo view)))
reloadFrameLookup ne ke actor {first} {cut} parent bit table action tag checked (Left distinct) found =
  (bit ** trans (l3r48CheckedForeignLookup ne ke actor first cut action tag checked distinct) found)
reloadFrameLookup ne ke actor {first} {cut} {component} {view} {undo} {program} parent bit table action tag checked (Right same) found =
  (True ** l3r48CheckedRetireLookup ne ke actor first cut tag (MkFiber component parent bit table (Reloading program undo view)) found
    (replace {p = \label => checkedApplyAction @{ne} @{ke} label first = Just (tag, cut)} same checked))

private
0 OwnedCursorSafe : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> name -> {first, end : SystemState name key value world error} -> Transitions first end -> Type
OwnedCursorSafe ne actor NoTransitions = Unit
OwnedCursorSafe ne actor (MoreTransitions step rest) =
  (ownedLifecycle ne actor (transitionAction step) = True -> cursorSafeLabel (transitionAction step) (transitionTag step) = True,
   OwnedCursorSafe ne actor rest)

private
0 emptyLifecycleSafe : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> ownedLifecycleWord ne actor trace = [] -> OwnedCursorSafe ne actor trace
emptyLifecycleSafe ne actor NoTransitions _ = ()
emptyLifecycleSafe ne actor (MoreTransitions step rest) empty = inspect (ownedLifecycle ne actor (transitionAction step)) Refl
  where
    0 inspect : (seen : Bool) -> ownedLifecycle ne actor (transitionAction step) = seen ->
      OwnedCursorSafe ne actor (MoreTransitions step rest)
    inspect True same = void (impossibleCons (trans (sym (visible same)) empty))
      where
        0 visible : ownedLifecycle ne actor (transitionAction step) = True ->
          ownedLifecycleWord ne actor (MoreTransitions step rest) = transitionAction step :: ownedLifecycleWord ne actor rest
        visible kept = rewrite kept in Refl
        0 impossibleCons : {a : Type} -> {x : a} -> {xs : List a} -> Not (x :: xs = [])
        impossibleCons Refl impossible
    inspect False same = (\present => void (absurd (trans (sym same) present)),
      emptyLifecycleSafe ne actor rest (trans (sym (invisible same)) empty))
      where
        0 invisible : ownedLifecycle ne actor (transitionAction step) = False ->
          ownedLifecycleWord ne actor (MoreTransitions step rest) = ownedLifecycleWord ne actor rest
        invisible notKept = rewrite notKept in Refl

private
0 decodeReloading : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {first, end : SystemState name key value world error} -> {tape : Transitions first end} ->
  {program : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {undo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  L3R48UndoSpine ne ke actor component view tape program undo endUndo ->
  InstalledTrace name key world error value ne ke actor tape ->
  (parent : Parent name) -> (bit : Bool) -> (table : OwnedTable key value (componentProvisions component)) ->
  lookupFiber @{ne} actor (registry first) = Just (MkFiber component parent bit table (Reloading program undo view)) ->
  (finalFiber : Fiber name key value world error) ->
  lookupFiber @{ne} actor (registry end) = Just finalFiber -> isActive (fiberLifecycle finalFiber) = True ->
  (ownedLifecycleWord ne actor tape = reloadWord actor program, OwnedCursorSafe ne actor tape)
decodeReloading {ne} {ke} {actor} (L3R48SpineFrame _ _ _ _ _ role next)
    (InstalledStep action tag checked rest _ later) parent bit table ready finalFiber endpoint active =
  case reloadFrameLookup ne ke actor parent bit table action tag checked role ready of
    (nextBit ** found) => case decodeReloading next later parent nextBit table found finalFiber endpoint active of
      (decoded, safe) =>
        (rewrite frameNotOwnLifecycle ne actor action role in decoded,
          (\present => void (absurd (trans (sym (frameNotOwnLifecycle ne actor action role)) present)), safe))
decodeReloading {name} {key} {world} {error} {value} {ne} {ke} {actor} {component} {view} {undo}
    (L3R48SpineEmptyFinish _ _ _ _ _ checked _ target _) (InstalledStep _ _ _ rest _ later)
    parent bit table ready finalFiber endpoint active =
  (rewrite ownLifecycleYes {name} {key} {world} {error} {value} ne actor (LAdvance actor) Refl Refl in
    cong (LAdvance actor ::) finished,
   (\_ => Refl, emptyLifecycleSafe ne actor rest finished))
  where
    0 finished : ownedLifecycleWord ne actor rest = []
    finished = activeLifecycleEmpty ne ke actor later component _ _ _ undo view target finalFiber endpoint active
decodeReloading {name} {key} {world} {error} {value} {ne} {ke} {actor} {component} {view} {undo}
    (L3R48SpineYield _ _ _ _ _ yielded next) (InstalledStep action tag checked rest _ later)
    parent bit table ready finalFiber endpoint active =
  case nativeDestination yielded of
    Left (Refl, stops, target) =>
      case activeLifecycleEmpty ne ke actor later component (nativeParent yielded) (nativeBit yielded)
        (localTable (stageAfter (nativeEvaluation yielded))) (pushLocalUndo @{ke} (componentProvisions component) undo (stageInverse (nativeEvaluation yielded)))
        view target finalFiber endpoint active of
        finished =>
          (rewrite exactAction in
            rewrite ownLifecycleYes {name} {key} {world} {error} {value} ne actor (LAdvance actor) Refl Refl in
            cong (LAdvance actor ::) finished,
           (\_ => rewrite exactAction in rewrite trans exactTag stops in Refl, emptyLifecycleSafe ne actor rest finished))
    Right (nextStage ** moreStages ** (Refl, iterates, target)) =>
      case decodeReloading next later (nativeParent yielded) (nativeBit yielded)
        (localTable (stageAfter (nativeEvaluation yielded))) target finalFiber endpoint active of
        (decoded, safe) =>
          (rewrite exactAction in
            rewrite ownLifecycleYes {name} {key} {world} {error} {value} ne actor (LAdvance actor) Refl Refl in
            cong (LAdvance actor ::) decoded,
           (\_ => rewrite exactAction in rewrite trans exactTag iterates in Refl, safe))
  where
    0 exactAction : action = LAdvance actor
    exactAction = cong transitionAction (nativeEdgeExact yielded)

    0 exactTag : tag = nativeTag yielded
    exactTag = cong transitionTag (nativeEdgeExact yielded)
decodeReloading (L3R48SpineDone _ _ _ _ _ _ readyActive _) installed parent bit table ready finalFiber endpoint active =
  void (disjoint (justInjective (trans (sym ready) readyActive)) Refl Refl)
  where
    0 disjoint : {a, b : Fiber name key value world error} -> a = b ->
      isActive (fiberLifecycle a) = False -> isActive (fiberLifecycle b) = True -> Void
    disjoint Refl no yes = absurd (trans (sym no) yes)

private
0 beginReloadWord : {name, key, world, error : Type} -> {value : key -> Type} -> {stage : Type} ->
  (actor : name) -> (program : List stage) ->
  LBegin {key} {world} {error} {value} actor :: reloadWord actor program = activationWord actor program
beginReloadWord actor [] = Refl
beginReloadWord actor (_ :: _) = Refl

||| Exhaustive lifecycle decoding, not just a subword: a supported actor's
||| full physical projection is its literal Begin/Advance activation. The
||| no-earlier certificate and the installed Active tail exclude extra slots.
export
0 decodeOpenLifecycle : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  LocatedInterleavedOpenEpisode name key world error value ne ke actor trace ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  lookupFiber @{ne} actor (registry end) = Just (MkFiber component parent bit table (Active undo view)) ->
  ownedLifecycleWord ne actor trace = activationWord actor (componentProgram component)
decodeOpenLifecycle {name} {key} {world} {error} {value} ne ke actor
    (MkLocatedInterleavedOpenEpisode before opened earlier (MkBeginStep checked) later installed noEarlier _ split)
    component parent bit table undo view endpoint =
  case l3r48OpeningSeed ne ke actor before opened (MkBeginStep checked) of
    (seedComponent ** seedParent ** seedTable ** seedView ** (_, _, source)) =>
      case l3r48ReadUndoSpine ne ke actor installed seedComponent seedParent False seedTable id seedView (componentProgram seedComponent)
        source (MkFiber component parent bit table (Active undo view)) endpoint Refl of
        (quiescent ** finalBit ** finalTable ** (spine, finalFound)) =>
          rewrite sym split in
          rewrite ownedLifecycleAppend ne actor earlier (MoreTransitions (Fired ne ke (LBegin actor) LBeginTag checked) later) in
          rewrite noOwnedLifecycle ne actor noEarlier in
          rewrite ownLifecycleYes {name} {key} {world} {error} {value} ne actor (LBegin actor) Refl Refl in
          trans (cong (LBegin actor ::) (fst (decodeReloading spine installed seedParent False seedTable source
            (MkFiber component parent bit table (Active undo view)) endpoint Refl)))
            (trans (beginReloadWord actor (componentProgram seedComponent))
              (cong (\c => activationWord actor (componentProgram c))
                (cong fiberComponent (justInjective (trans (sym finalFound) endpoint)))))

private
0 ownedSafetyAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> {first, cut, end : SystemState name key value world error} ->
  (before : Transitions first cut) -> (after : Transitions cut end) ->
  OwnedCursorSafe ne actor before -> OwnedCursorSafe ne actor after -> OwnedCursorSafe ne actor (appendTransitions before after)
ownedSafetyAppend ne actor NoTransitions after _ safe = safe
ownedSafetyAppend ne actor (MoreTransitions step rest) after (here, later) safe = (here, ownedSafetyAppend ne actor rest after later safe)

private
0 openOwnedSafety : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {first, end : SystemState name key value world error} -> {tape : Transitions first end} ->
  LocatedInterleavedOpenEpisode name key world error value ne ke actor tape -> L3R65ActiveRow ne end actor -> OwnedCursorSafe ne actor tape
openOwnedSafety ne ke actor (MkLocatedInterleavedOpenEpisode before opened earlier (MkBeginStep checked) later installed noEarlier _ split)
    (MkL3R65ActiveRow component parent bit table undo view endpoint) =
  case l3r48OpeningSeed ne ke actor before opened (MkBeginStep checked) of
    (seedComponent ** seedParent ** seedTable ** seedView ** (_, _, source)) =>
      case l3r48ReadUndoSpine ne ke actor installed seedComponent seedParent False seedTable id seedView (componentProgram seedComponent)
        source (MkFiber component parent bit table (Active undo view)) endpoint Refl of
        (quiescent ** finalBit ** finalTable ** (spine, finalFound)) =>
          rewrite sym split in ownedSafetyAppend ne actor earlier (MoreTransitions (Fired ne ke (LBegin actor) LBeginTag checked) later)
            (emptyLifecycleSafe ne actor earlier (noOwnedLifecycle ne actor noEarlier))
            (\_ => Refl, snd (decodeReloading spine installed seedParent False seedTable source
              (MkFiber component parent bit table (Active undo view)) endpoint Refl))

private
0 nonLifeCursorSafe : {name, key, world, error : Type} -> {value : key -> Type} ->
  (action : Action name key value world error) -> (tag : RuleTag) -> isLifecycleAction action = False -> cursorSafeLabel action tag = True
nonLifeCursorSafe (OInsert _ _ _) _ _ = Refl
nonLifeCursorSafe (ORetire _) _ _ = Refl
nonLifeCursorSafe (ORemove _) _ _ = Refl
nonLifeCursorSafe (LBegin _) _ Refl impossible
nonLifeCursorSafe (LAdvance _) _ Refl impossible
nonLifeCursorSafe (LDivert _) _ Refl impossible
nonLifeCursorSafe (LLeave _) _ Refl impossible
nonLifeCursorSafe (LUnload _) _ Refl impossible

private
0 allOwnersSafe : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, end : SystemState name key value world error} ->
  {tape : Transitions first end} -> {actions : List (Action name key value world error)} ->
  (word : CanonicalWord ne ke actions tape) -> ((actor : name) -> OwnedCursorSafe ne actor tape) -> cursorWordSafe word = True
allOwnersSafe WordEnd _ = Refl
allOwnersSafe {name} {key} {world} {error} {value} {ne} (WordStep action tag checked tape next) all =
  rewrite current (isLifecycleAction action) Refl in allOwnersSafe next (\actor => snd (all actor))
  where
    0 current : (seen : Bool) -> isLifecycleAction action = seen -> cursorSafeLabel action tag = True
    current False exact = nonLifeCursorSafe action tag exact
    current True exact = fst (all (actionOwner action)) (ownLifecycleYes ne (actionOwner action) action exact Refl)

||| Native closing-free quiet tapes from the empty registry pass the cursor
||| safety recheck. Both the actual nonempty stages and literal empty Finish
||| are accounted for; no additional non-recovery law is imposed.
export
0 closingFreeCursorSafe : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {actions : List (Action name key value world error)} ->
  (word : CanonicalWord ne ke actions trace) -> ReplayInvariantBundle name key world error value protocol ne ke trace ->
  NoClosingEpisodes name key world error value ne ke trace -> cursorWordSafe word = True
closingFreeCursorSafe ne ke protocol {end} {trace} word replay noClosing =
  allOwnersSafe word (\actor => decode actor (isSupported @{ne} @{ke} actor end) Refl)
  where
    0 decode : (actor : name) -> (seen : Bool) -> isSupported @{ne} @{ke} actor end = seen -> OwnedCursorSafe ne actor trace
    decode actor False absent = emptyLifecycleSafe ne actor trace (noOwnedLifecycle ne actor
      (unsupportedTakesNoLifecycle (closingFreeTraceShapeSpike ne ke protocol trace noClosing replay) actor absent))
    decode actor True supported = openOwnedSafety ne ke actor
      (supportedOpenEpisode (closingFreeTraceShapeSpike ne ke protocol trace noClosing replay) actor supported)
      (l3r65ReadActiveRow ne end actor (trans (sym (replaySupportMatchesActive replay actor)) supported))
