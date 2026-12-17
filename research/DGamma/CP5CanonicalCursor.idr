module DGamma.CP5CanonicalCursor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionBoundaryRetained
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionSelectedForeignOrchestration

import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5L3R48AdvanceRead
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.CP5L3R48OpeningSeed
import DGamma.CP5L3R48ReadCheckedAdvance
import DGamma.CP5L3R48StageYield
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe

import Decidable.Equality

%default total
%unbound_implicits off

||| L-Iter consumes a non-last stage; only a genuinely empty component can
||| be Reloading with no steps. A nonempty last yield goes straight to Active.
public export
record LiteralProgramSuffix {stage : Type} (full, remaining : List stage) where
  constructor MkLiteralProgramSuffix
  0 literalSuffix : ReachableSuffix full remaining
  0 emptyCursorStartsEmpty : remaining = [] -> full = []

public export
0 LiteralCursor : {name, key, world, error : Type} -> {value : key -> Type} -> Fiber name key value world error -> Type
LiteralCursor (MkFiber component _ _ _ (Reloading rest _ _)) = LiteralProgramSuffix (componentProgram component) rest
LiteralCursor _ = Unit

public export
0 LiteralCursors : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> SystemState name key value world error -> Type
LiteralCursors {name} {key} {world} {error} {value} ne cut =
  (actor : name) -> (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry cut) = Just cell -> LiteralCursor cell

export
0 literalCursorsEmpty : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (cut : SystemState name key value world error) -> bindings (registry cut) = [] -> LiteralCursors ne cut
literalCursorsEmpty ne (MkSystemState _ (MkCoeffectContext [] _)) _ _ _ found = void (nothingIsNotJust found)
literalCursorsEmpty ne (MkSystemState _ (MkCoeffectContext (_ :: _) _)) Refl _ _ _ impossible

private
0 cursorLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (cut : SystemState name key value world error) ->
  (seen : Fiber name key value world error) -> lookupFiber @{ne} actor (registry cut) = Just seen -> LiteralCursor seen ->
  (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry cut) = Just cell -> LiteralCursor cell
cursorLookup ne actor cut seen found valid cell exact = replace {p = LiteralCursor} (justInjective (trans (sym found) exact)) valid

private
0 appendSuffix : {a : Type} -> {full, rest, tail : List a} ->
  ReachableSuffix full rest -> ReachableSuffix rest tail -> ReachableSuffix full tail
appendSuffix SuffixHere exact = exact
appendSuffix (SuffixLater before) exact = SuffixLater (appendSuffix before exact)

export
0 reloadHeadMember : {a : Type} -> {full, rest : List a} -> {head : a} -> ReachableSuffix full (head :: rest) -> Elem head full
reloadHeadMember SuffixHere = Here
reloadHeadMember (SuffixLater later) = There (reloadHeadMember later)

private
0 retireCursor : {name, key, world, error : Type} -> {value : key -> Type} ->
  (cell : Fiber name key value world error) -> LiteralCursor cell -> LiteralCursor (retireFiber cell)
retireCursor {name} {key} {world} {error} {value} (MkFiber component parent bit table life) suffix = keep life suffix
  where
    0 keep : (phase : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)) ->
      LiteralCursor (MkFiber component parent bit table phase) -> LiteralCursor (MkFiber component parent True table phase)
    keep (Reloading _ _ _) evidence = evidence
    keep (Inactive _) _ = ()
    keep (Active _ _) _ = ()
    keep (Unloading _ _ _) _ = ()

private
0 unboundLookup : {key : Type} -> {v : key -> Type} -> (eq : DecEq key) -> (actor : key) ->
  (items : List (Binding key v)) -> Not (Elem actor (bindingKeys items)) -> lookupEntries @{eq} actor items = Nothing
unboundLookup eq actor [] missing = Refl
unboundLookup eq actor (Bind current value :: rest) missing with (decEq @{eq} actor current)
  unboundLookup eq actor (Bind actor value :: rest) missing | Yes Refl = void (missing Here)
  unboundLookup eq actor (Bind current value :: rest) missing | No distinct = unboundLookup eq actor rest (missing . There)

private
0 noRemovedFiber : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (actor : name) -> (source : Registry name key value world error) -> lookupFiber {name} {key} {value} {world} {error} @{ne} actor (deleteBinding @{ne} actor source) = Nothing
noRemovedFiber ne actor (MkCoeffectContext entries unique) = unboundLookup ne actor (deleteEntries @{ne} actor entries)
  (deletedKeyNotElem @{ne} actor entries unique)

export
0 rawBeginTag : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) ->
  (actor : name) -> (cut, target : SystemState name key value world error) -> (tag : RuleTag) ->
  applyAction @{ne} @{ke} (LBegin actor) cut = Just (tag, target) -> tag = LBeginTag
rawBeginTag ne ke actor cut target tag ran with (lookupFiber @{ne} actor (registry cut))
  rawBeginTag ne ke actor cut target tag ran | Nothing = void (nothingIsNotJust ran)
  rawBeginTag ne ke actor cut target tag ran | Just fiber with (fiberLifecycle fiber)
    rawBeginTag ne ke actor cut target tag ran | Just fiber | Inactive Nothing with (targetFiber @{ne} @{ke} fiber (registry cut))
      rawBeginTag ne ke actor cut target tag ran | Just fiber | Inactive Nothing | Nothing = void (nothingIsNotJust ran)
      rawBeginTag ne ke actor cut target tag ran | Just fiber | Inactive Nothing | Just _ = cong fst (sym (justInjective ran))
    rawBeginTag ne ke actor cut target tag ran | Just fiber | Inactive (Just _) = void (nothingIsNotJust ran)
    rawBeginTag ne ke actor cut target tag ran | Just fiber | Reloading _ _ _ = void (nothingIsNotJust ran)
    rawBeginTag ne ke actor cut target tag ran | Just fiber | Active _ _ = void (nothingIsNotJust ran)
    rawBeginTag ne ke actor cut target tag ran | Just fiber | Unloading _ _ _ = void (nothingIsNotJust ran)

private
0 beginCursor : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) ->
  (actor : name) -> (cut, target : SystemState name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{ne} @{ke} (LBegin actor) cut = Just (tag, target) ->
  (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry target) = Just cell -> LiteralCursor cell
beginCursor ne ke actor cut target tag checked cell observed =
  case l3r48OpeningSeed ne ke actor cut target (MkBeginStep (replace {p = \label =>
    checkedApplyAction @{ne} @{ke} (LBegin actor) cut = Just (label, target)}
      (rawBeginTag ne ke actor cut target tag (checkedActionProjects ne ke (LBegin actor) cut target tag checked)) checked)) of
    (component ** parent ** table ** view ** (_, _, found)) =>
      cursorLookup ne actor target (MkFiber component parent False table (Reloading (componentProgram component) id view)) found
        (MkLiteralProgramSuffix SuffixHere id) cell observed

private
0 consIsNotEmpty : {a : Type} -> {x : a} -> {xs : List a} -> Not (x :: xs = [])
consIsNotEmpty Refl impossible

private
0 advanceCursor : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) ->
  (actor : name) -> (cut, target : SystemState name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{ne} @{ke} (LAdvance actor) cut = Just (tag, target) -> noRecoveryLabel (the (Action name key value world error) (LAdvance actor)) tag = True ->
  LiteralCursors ne cut ->
  (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry target) = Just cell -> LiteralCursor cell
advanceCursor {name} {key} {world} {error} {value} ne ke actor cut target tag checked safe cursor cell observed =
  start (lookupFiber @{ne} actor (registry cut)) Refl
  where
    0 raw : applyAction @{ne} @{ke} (LAdvance actor) cut = Just (tag, target)
    raw = checkedActionProjects ne ke (LAdvance actor) cut target tag checked

    0 noRecoveryTag : Either (tag = LRaiseTag) (tag = LDivertTag) -> Void
    noRecoveryTag (Left failed) = absurd (trans (sym (cong (noRecoveryLabel (the (Action name key value world error) (LAdvance actor))) failed)) safe)
    noRecoveryTag (Right diverted) = absurd (trans (sym (cong (noRecoveryLabel (the (Action name key value world error) (LAdvance actor))) diverted)) safe)

    0 contradicts : applyAction @{ne} @{ke} (LAdvance actor) cut = Nothing -> LiteralCursor cell
    contradicts absent = void (nothingIsNotJust (trans (sym absent) raw))

    0 start : (seen : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry cut) = seen -> LiteralCursor cell
    start Nothing found = contradicts (rewrite found in Refl)
    start (Just (MkFiber _ _ _ _ (Inactive _))) found = contradicts (rewrite found in Refl)
    start (Just (MkFiber _ _ _ _ (Active _ _))) found = contradicts (rewrite found in Refl)
    start (Just (MkFiber _ _ _ _ (Unloading _ _ _))) found = contradicts (rewrite found in Refl)
    start (Just (MkFiber component parent bit table (Reloading remaining undo view))) found =
      case advanceRead (l3r48ReadCheckedAdvance ne ke actor cut target tag component parent bit table undo view remaining found checked) of
        Left (badTag, _) => void (noRecoveryTag badTag)
        Right (Left (_, _, active)) => cursorLookup ne actor target (MkFiber component parent bit table (Active undo view))
          active () cell observed
        Right (Right (step ** rest ** yielded ** (_, Left (_, _, active)))) =>
          cursorLookup ne actor target (MkFiber component parent bit (localTable (stageAfter yielded))
            (Active (pushLocalUndo @{ke} (componentProvisions component) undo (stageInverse yielded)) view)) active () cell observed
        Right (Right (step ** rest ** yielded ** (suffix, Right (next ** more ** (nonempty, _, waiting))))) =>
          cursorLookup ne actor target (MkFiber component parent bit (localTable (stageAfter yielded))
            (Reloading rest (pushLocalUndo @{ke} (componentProvisions component) undo (stageInverse yielded)) view)) waiting
            (MkLiteralProgramSuffix (appendSuffix (replace {p = ReachableSuffix (componentProgram component)} suffix
               (literalSuffix (cursor actor (MkFiber component parent bit table (Reloading remaining undo view)) found)))
               (SuffixLater SuffixHere)) (\isEmpty => void (consIsNotEmpty (trans (sym nonempty) isEmpty)))) cell observed

public export
cursorSafeLabel : {name, key, world, error : Type} -> {value : key -> Type} -> Action name key value world error -> RuleTag -> Bool
cursorSafeLabel (LUnload _) _ = False
cursorSafeLabel action tag = noRecoveryLabel action tag

private
0 ownCursor : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) ->
  (action : Action name key value world error) -> (tag : RuleTag) -> (before, afterState : SystemState name key value world error) ->
  checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState) -> cursorSafeLabel action tag = True ->
  LiteralCursors ne before -> (cell : Fiber name key value world error) ->
  lookupFiber @{ne} (actionOwner action) (registry afterState) = Just cell -> LiteralCursor cell
ownCursor ne ke action@(OInsert actor parent component) tag before@(MkSystemState ambient source) afterState checked safe known cell observed =
  case foreignInsertPlanView ne ke actor parent component ambient source tag afterState
    (checkedActionProjects ne ke action before afterState tag checked) of
    MkForeignInsertPlanView absent _ => cursorLookup ne actor
      (MkSystemState ambient (insertBinding @{ne} actor (freshFiber component parent) source absent)) (freshFiber component parent)
      (lookupInserted @{ne} actor (freshFiber component parent) source absent) () cell observed
ownCursor ne ke action@(ORetire actor) tag before@(MkSystemState ambient source) afterState checked safe known cell observed =
  case retireSuccessView ne ke actor ambient source tag afterState (checkedActionProjects ne ke action before afterState tag checked) of
    MkRetireSuccessView old found => cursorLookup ne actor
      (MkSystemState ambient (replaceBinding @{ne} actor (retireFiber old) source)) (retireFiber old)
      (lookupReplacedFiber @{ne} actor old (retireFiber old) source found) (retireCursor old (known actor old found)) cell observed
ownCursor ne ke action@(ORemove actor) tag before@(MkSystemState ambient source) afterState checked safe known cell observed =
  case removeSuccessView ne ke actor ambient source tag afterState (checkedActionProjects ne ke action before afterState tag checked) of
    MkRemoveSuccessView _ _ _ _ => void (nothingIsNotJust (trans (sym (noRemovedFiber ne actor source)) observed))
ownCursor ne ke (LBegin actor) tag before afterState checked safe known cell observed = beginCursor ne ke actor before afterState tag checked cell observed
ownCursor ne ke (LAdvance actor) tag before afterState checked safe known cell observed = advanceCursor ne ke actor before afterState tag checked safe known cell observed
ownCursor ne ke (LDivert _) _ _ _ _ Refl _ _ _ impossible
ownCursor ne ke (LLeave _) _ _ _ _ Refl _ _ _ impossible
ownCursor ne ke (LUnload _) _ _ _ _ Refl _ _ _ impossible

||| Running a closing-free native action either frames a cursor, starts its
||| literal program, advances strictly into that program, or ends the cursor.
export
0 literalCursorsStep : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) ->
  (action : Action name key value world error) -> (tag : RuleTag) -> (before, afterState : SystemState name key value world error) ->
  checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState) -> cursorSafeLabel action tag = True ->
  LiteralCursors ne before -> LiteralCursors ne afterState
literalCursorsStep ne ke action tag before afterState checked safe known actor cell observed =
  case decEq @{ne} actor (actionOwner action) of
    Yes same => ownCursor ne ke action tag before afterState checked safe known cell
      (replace {p = \selected => lookupFiber @{ne} selected (registry afterState) = Just cell} same observed)
    No foreign => known actor cell (trans (sym (l3r48CheckedForeignLookup ne ke actor before afterState action tag checked foreign)) observed)

||| A closure-free checking token, with the exact catalog equation erased.
||| A birth may have several authenticated tags, e.g. if the actual matched
||| originals yielded one component in different parent program slots.
public export
record CatalogEntry {key, world, error : Type} {value : key -> Type}
  (protocol : RegistrationProtocol key value world error) (component : Component key value world error) where
  constructor MkCatalogEntry
  catalogTag : Nat
  0 catalogExact : registrationCatalog protocol catalogTag = Just component

public export
0 ActionCatalogEntries : {name, key, world, error : Type} -> {value : key -> Type} ->
  RegistrationProtocol key value world error -> Action name key value world error -> Type
ActionCatalogEntries protocol (OInsert _ (ChildOf _) component) = List (CatalogEntry protocol component)
ActionCatalogEntries _ _ = Unit

private
0 readEntry : {key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {component : Component key value world error} ->
  (tag : Nat) -> List (CatalogEntry protocol component) -> Maybe (registrationCatalog protocol tag = Just component)
readEntry tag [] = Nothing
readEntry tag (MkCatalogEntry entry exact :: rest) = case decEq entry tag of
  Yes equal => Just (trans (sym (cong (registrationCatalog protocol) equal)) exact)
  No _ => readEntry tag rest

private
0 readRank : {key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (component : Component key value world error) ->
  Maybe (rank : Nat ** registrationRank protocol component = Just rank)
readRank protocol component with (registrationRank protocol component) proof ranked
  readRank protocol component | Nothing = Nothing
  readRank protocol component | Just rank = Just (rank ** Refl)

||| Check a genuine source license from the reached parent cursor. The only
||| closure equalities used are the catalog equations carried by original
||| native births; no equality test on components or programs is attempted.
export
0 checkActionLicense : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) ->
  (action : Action name key value world error) -> (cut : SystemState name key value world error) ->
  LiteralCursors ne cut -> ActionCatalogEntries protocol action -> Maybe (RegistrationStepProvenance protocol ne action cut)
checkActionLicense protocol ne (OInsert actor Root component) cut known _ = readRank protocol component
checkActionLicense {name} {key} {world} {error} {value} protocol ne (OInsert child (ChildOf parent) component) cut known allowed =
  inspect (lookupFiber @{ne} parent (registry cut)) Refl
  where
    0 inspect : (seen : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} parent (registry cut) = seen ->
      Maybe (ParentRegistrationYield protocol ne parent component cut)
    inspect (Just (MkFiber parentComponent p bit table (Reloading (step :: rest) undo view))) found =
      case readRank protocol parentComponent of
        Nothing => Nothing
        Just (parentRank ** parentRanked) => case readRank protocol component of
          Nothing => Nothing
          Just (childRank ** childRanked) => checkTag parentRank parentRanked childRank childRanked (registrationYieldTag step) Refl
      where
        0 checkTag : (parentRank : Nat) -> registrationRank protocol parentComponent = Just parentRank ->
          (childRank : Nat) -> registrationRank protocol component = Just childRank -> (seen : Maybe Nat) -> registrationYieldTag step = seen ->
          Maybe (ParentRegistrationYield protocol ne parent component cut)
        checkTag parentRank parentRanked childRank childRanked Nothing exact = Nothing
        checkTag parentRank parentRanked childRank childRanked (Just tag) exact = case readEntry tag allowed of
          Nothing => Nothing
          Just cataloged => Just (MkParentRegistrationYield (MkFiber parentComponent p bit table (Reloading (step :: rest) undo view))
            found step rest undo view Refl
            (reloadHeadMember (literalSuffix (known parent (MkFiber parentComponent p bit table (Reloading (step :: rest) undo view)) found)))
            parentRank childRank parentRanked childRanked tag exact cataloged)
    inspect _ _ = Nothing
checkActionLicense protocol ne (ORetire _) cut known _ = Just ()
checkActionLicense protocol ne (ORemove _) cut known _ = Just ()
checkActionLicense protocol ne (LBegin _) cut known _ = Just ()
checkActionLicense protocol ne (LAdvance _) cut known _ = Just ()
checkActionLicense protocol ne (LDivert _) cut known _ = Just ()
checkActionLicense protocol ne (LLeave _) cut known _ = Just ()
checkActionLicense protocol ne (LUnload _) cut known _ = Just ()

public export
0 WordCatalogEntries : {name, key, world, error : Type} -> {value : key -> Type} ->
  RegistrationProtocol key value world error -> List (Action name key value world error) -> Type
WordCatalogEntries protocol [] = Unit
WordCatalogEntries protocol (head :: rest) = (ActionCatalogEntries protocol head, WordCatalogEntries protocol rest)

private
0 cursorNoRecovery : {name, key, world, error : Type} -> {value : key -> Type} ->
  (action : Action name key value world error) -> (tag : RuleTag) -> cursorSafeLabel action tag = True -> noRecoveryLabel action tag = True
cursorNoRecovery (LUnload _) _ Refl impossible
cursorNoRecovery (LBegin _) _ exact = exact
cursorNoRecovery (LAdvance _) _ exact = exact
cursorNoRecovery (LDivert _) _ exact = exact
cursorNoRecovery (LLeave _) _ exact = exact
cursorNoRecovery (OInsert _ _ _) _ exact = exact
cursorNoRecovery (ORetire _) _ exact = exact
cursorNoRecovery (ORemove _) _ exact = exact

private
0 checkLicensedSpine : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, end : SystemState name key value world error} ->
  {actions : List (Action name key value world error)} -> {trace : Transitions initial end} ->
  (protocol : RegistrationProtocol key value world error) -> (tape : CanonicalWord ne ke actions trace) ->
  WordCatalogEntries protocol actions -> LiteralCursors ne initial ->
  Maybe (WordLicenses protocol tape, wordNeverRecovers tape = True)
checkLicensedSpine protocol WordEnd _ _ = Just ((), Refl)
checkLicensedSpine {ne} {ke} {initial} protocol (WordStep {middle} action tag checked tape later) (entries, entriesLater) cursor =
  case decEq (cursorSafeLabel action tag) True of
    No _ => Nothing
    Yes safe => case checkActionLicense protocol ne action initial cursor entries of
      Nothing => Nothing
      Just allowed => case checkLicensedSpine protocol later entriesLater (literalCursorsStep ne ke action tag initial middle checked safe cursor) of
        Nothing => Nothing
        Just (more, suffix) => Just ((allowed, more), (rewrite cursorNoRecovery action tag safe in suffix))

||| A replay rechecks real registration provenance rather than borrowing a
||| source license at a different cut. Starting empty proves cursor validity
||| at every candidate boundary. Escaping/recovery actions are rejected;
||| consequently the native retirement-at-recovery obligation is vacuous.
export
0 checkWordDiscipline : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, end : SystemState name key value world error} ->
  {actions : List (Action name key value world error)} -> {trace : Transitions initial end} ->
  (protocol : RegistrationProtocol key value world error) -> (tape : CanonicalWord ne ke actions trace) ->
  bindings (registry initial) = [] -> WordCatalogEntries protocol actions ->
  Maybe (RegistrationDiscipline protocol ne trace)
checkWordDiscipline {ne} {initial} protocol tape empty entries =
  case checkLicensedSpine protocol tape entries (literalCursorsEmpty ne initial empty) of
    Nothing => Nothing
    Just (licenses, noRecovery) => Just (wordDiscipline protocol tape licenses noRecovery)

public export
0 cursorWordSafe : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, end : SystemState name key value world error} ->
  {actions : List (Action name key value world error)} -> {trace : Transitions initial end} -> CanonicalWord ne ke actions trace -> Bool
cursorWordSafe WordEnd = True
cursorWordSafe (WordStep action tag checked rest later) = cursorSafeLabel action tag && cursorWordSafe later

||| Read back the candidate's actual prefix cursor invariant at an occurrence.
export
0 cursorAtOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, end, before, afterState : SystemState name key value world error} ->
  {actions : List (Action name key value world error)} -> {trace : Transitions initial end} ->
  (word : CanonicalWord ne ke actions trace) -> cursorWordSafe word = True -> LiteralCursors ne initial ->
  (step : Transition before afterState) -> OccursIn step trace ->
  (cursorSafeLabel (transitionAction step) (transitionTag step) = True, LiteralCursors ne before)
cursorAtOccurrence WordEnd safe cursors step none = void (noOccurrenceInEmpty none)
cursorAtOccurrence (WordStep action tag checked tail later) safe cursors _ OccursHere =
  (boolAndLeft (cursorSafeLabel action tag) (cursorWordSafe later) safe, cursors)
cursorAtOccurrence {ne} {ke} {initial} (WordStep {middle} action tag checked tail later) safe cursors step (OccursLater present) =
  cursorAtOccurrence later (boolAndRight (cursorSafeLabel action tag) (cursorWordSafe later) safe)
    (literalCursorsStep ne ke action tag initial middle checked (boolAndLeft (cursorSafeLabel action tag) (cursorWordSafe later) safe) cursors)
    step present

private
0 readEntryComplete : {key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {component : Component key value world error} ->
  (tag : Nat) -> (entries : List (CatalogEntry protocol component)) -> Elem tag (map catalogTag entries) ->
  isJust (readEntry tag entries) = True
readEntryComplete tag [] none = void (uninhabited none)
readEntryComplete tag (MkCatalogEntry first known :: rest) member with (decEq first tag)
  readEntryComplete tag (MkCatalogEntry first known :: rest) member | Yes _ = Refl
  readEntryComplete tag (MkCatalogEntry tag known :: rest) Here | No reject = void (reject Refl)
  readEntryComplete tag (MkCatalogEntry first known :: rest) (There later) | No _ = readEntryComplete tag rest later

private
0 readRankComplete : {key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (component : Component key value world error) ->
  (wanted : Nat) -> registrationRank protocol component = Just wanted -> isJust (readRank protocol component) = True
readRankComplete protocol component wanted known with (registrationRank protocol component)
  readRankComplete protocol component wanted known | Nothing = void (nothingIsNotJust known)
  readRankComplete protocol component wanted known | Just _ = Refl

private
0 justReadback : {a : Type} -> (observed : Maybe a) -> isJust observed = True -> (value : a ** observed = Just value)
justReadback Nothing Refl impossible
justReadback (Just entry) _ = (entry ** Refl)

||| The actual reached tag of a generated birth is covered by its finite
||| catalog annotations. For every other rule, no tag selection is needed.
public export
0 ActualTagApproved : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) ->
  (action : Action name key value world error) -> {cut : SystemState name key value world error} ->
  ActionCatalogEntries protocol action -> RegistrationStepProvenance protocol ne action cut -> Type
ActualTagApproved protocol ne (OInsert _ (ChildOf _) _) allowed license = Elem (yieldTag license) (map catalogTag allowed)
ActualTagApproved _ _ _ _ _ = Unit

private
0 checkActionLicenseComplete : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) ->
  (action : Action name key value world error) -> (cut : SystemState name key value world error) ->
  (known : LiteralCursors ne cut) -> (allowed : ActionCatalogEntries protocol action) ->
  (actual : RegistrationStepProvenance protocol ne action cut) -> ActualTagApproved protocol ne action {cut} allowed actual ->
  isJust (checkActionLicense protocol ne action cut known allowed) = True
checkActionLicenseComplete protocol ne (OInsert _ Root component) cut known allowed (rank ** ranked) _ =
  readRankComplete protocol component rank ranked
checkActionLicenseComplete {name} {key} {world} {error} {value} protocol ne (OInsert child (ChildOf parent) component) cut known allowed
  actual@(MkParentRegistrationYield parentFiber found step rest undo view phase parentMember parentRank childRank parentRanked childRanked tag tagged catalog) approved =
  describe parentFiber found step rest undo view phase parentMember parentRank childRank parentRanked childRanked tag tagged catalog approved
  where
    0 describe : (fiber : Fiber name key value world error) -> lookupFiber @{ne} parent (registry cut) = Just fiber ->
      (stage : StepEffect key value world error (dependencies (componentDependencies (fiberComponent fiber))) (componentProvisions (fiberComponent fiber))) ->
      (tail : List (StepEffect key value world error (dependencies (componentDependencies (fiberComponent fiber))) (componentProvisions (fiberComponent fiber)))) ->
      (prior : LocalState key value world (componentProvisions (fiberComponent fiber)) -> LocalState key value world (componentProvisions (fiberComponent fiber))) ->
      (committed : View name (dependencies (componentDependencies (fiberComponent fiber)))) ->
      fiberLifecycle fiber = Reloading (stage :: tail) prior committed -> Elem stage (componentProgram (fiberComponent fiber)) ->
      (parentRank, childRank : Nat) -> registrationRank protocol (fiberComponent fiber) = Just parentRank ->
      registrationRank protocol component = Just childRank -> (tag : Nat) -> registrationYieldTag stage = Just tag ->
      registrationCatalog protocol tag = Just component -> Elem tag (map catalogTag allowed) ->
      isJust (checkActionLicense protocol ne (OInsert child (ChildOf parent) component) cut known allowed) = True
    describe (MkFiber parentComp parentRef bit table _) found stage tail prior committed Refl parentMember pr cr pRank cRank tag tagged catalog approved =
      case justReadback (readEntry tag allowed) (readEntryComplete tag allowed approved) of
        (_ ** exact) => rewrite found in rewrite pRank in rewrite cRank in rewrite tagged in rewrite exact in Refl
checkActionLicenseComplete protocol ne (ORetire _) cut known allowed actual approved = Refl
checkActionLicenseComplete protocol ne (ORemove _) cut known allowed actual approved = Refl
checkActionLicenseComplete protocol ne (LBegin _) cut known allowed actual approved = Refl
checkActionLicenseComplete protocol ne (LAdvance _) cut known allowed actual approved = Refl
checkActionLicenseComplete protocol ne (LDivert _) cut known allowed actual approved = Refl
checkActionLicenseComplete protocol ne (LLeave _) cut known allowed actual approved = Refl
checkActionLicenseComplete protocol ne (LUnload _) cut known allowed actual approved = Refl

||| Bootstrap evidence read from the actual native source: each replay
||| prefix is licensed, and each true source yield uses an annotated tag.
public export
0 WordTagsApproved : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, end : SystemState name key value world error} ->
  {actions : List (Action name key value world error)} -> {trace : Transitions initial end} ->
  (protocol : RegistrationProtocol key value world error) -> CanonicalWord ne ke actions trace -> WordCatalogEntries protocol actions -> Type
WordTagsApproved protocol WordEnd _ = Unit
WordTagsApproved {ne} {initial} protocol (WordStep action tag checked tape later) (entries, entriesLater) =
  (actual : RegistrationStepProvenance protocol ne action initial **
    (ActualTagApproved protocol ne action {cut = initial} entries actual, WordTagsApproved protocol later entriesLater))

private
0 decidesTrue : (flag : Bool) -> flag = True -> (accepted : flag = True ** decEq flag True = Yes accepted)
decidesTrue False Refl impossible
decidesTrue True _ = (Refl ** Refl)

private
0 checkLicensedSpineComplete : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, end : SystemState name key value world error} ->
  {actions : List (Action name key value world error)} -> {trace : Transitions initial end} ->
  (protocol : RegistrationProtocol key value world error) -> (word : CanonicalWord ne ke actions trace) ->
  (entries : WordCatalogEntries protocol actions) -> (current : LiteralCursors ne initial) ->
  cursorWordSafe word = True -> WordTagsApproved protocol word entries ->
  isJust (checkLicensedSpine protocol word entries current) = True
checkLicensedSpineComplete protocol WordEnd _ _ _ _ = Refl
checkLicensedSpineComplete {ne} {ke} {initial} protocol (WordStep {middle} action tag checked rest next)
  (entries, entriesLater) current safe (actual ** (approved, restApproved)) =
  case decidesTrue (cursorSafeLabel action tag) (boolAndLeft (cursorSafeLabel action tag) (cursorWordSafe next) safe) of
    (edgeSafe ** safeCheck) => case justReadback (checkActionLicense protocol ne action initial current entries)
        (checkActionLicenseComplete protocol ne action initial current entries actual approved) of
      (_ ** here) => case justReadback (checkLicensedSpine protocol next entriesLater
        (literalCursorsStep ne ke action tag initial middle checked edgeSafe current))
          (checkLicensedSpineComplete protocol next entriesLater (literalCursorsStep ne ke action tag initial middle checked edgeSafe current)
            (boolAndRight (cursorSafeLabel action tag) (cursorWordSafe next) safe) restApproved) of
        ((_, _) ** later) => rewrite safeCheck in rewrite here in rewrite later in Refl

||| The discipline check is complete for actually approved source tags.
||| This bootstraps the candidate search without assuming a successful check.
export
0 checkWordDisciplineAccepts : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, end : SystemState name key value world error} ->
  {actions : List (Action name key value world error)} -> {trace : Transitions initial end} ->
  (protocol : RegistrationProtocol key value world error) -> (word : CanonicalWord ne ke actions trace) ->
  (empty : bindings (registry initial) = []) -> (entries : WordCatalogEntries protocol actions) ->
  cursorWordSafe word = True -> WordTagsApproved protocol word entries ->
  isJust (checkWordDiscipline protocol word empty entries) = True
checkWordDisciplineAccepts {ne} {initial} protocol word empty entries safe accepted =
  case justReadback (checkLicensedSpine protocol word entries (literalCursorsEmpty ne initial empty))
    (checkLicensedSpineComplete protocol word entries (literalCursorsEmpty ne initial empty) safe accepted) of
    ((_, _) ** complete) => rewrite complete in Refl

private
0 childLicenseRequiresEntry : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) ->
  (child, parent : name) -> (component : Component key value world error) ->
  (cut : SystemState name key value world error) -> (cursor : LiteralCursors ne cut) ->
  isJust (checkActionLicense protocol ne (OInsert child (ChildOf parent) component) cut cursor []) = False
childLicenseRequiresEntry protocol ne child parent component cut cursor with (lookupFiber @{ne} parent (registry cut)) proof found
  childLicenseRequiresEntry protocol ne child parent component cut cursor | Nothing = Refl
  childLicenseRequiresEntry protocol ne child parent component cut cursor | Just (MkFiber body p bit table (Inactive outcome)) = Refl
  childLicenseRequiresEntry protocol ne child parent component cut cursor | Just (MkFiber body p bit table (Active undo view)) = Refl
  childLicenseRequiresEntry protocol ne child parent component cut cursor | Just (MkFiber body p bit table (Unloading undo view outcome)) = Refl
  childLicenseRequiresEntry protocol ne child parent component cut cursor | Just (MkFiber body p bit table (Reloading [] undo view)) = Refl
  childLicenseRequiresEntry protocol ne child parent component cut cursor | Just (MkFiber body p bit table (Reloading (step :: rest) undo view))
      with (readRank protocol body)
    childLicenseRequiresEntry protocol ne child parent component cut cursor | Just (MkFiber body p bit table (Reloading (step :: rest) undo view)) | Nothing = Refl
    childLicenseRequiresEntry protocol ne child parent component cut cursor | Just (MkFiber body p bit table (Reloading (step :: rest) undo view)) | Just (_ ** _)
        with (readRank protocol component)
      childLicenseRequiresEntry protocol ne child parent component cut cursor | Just (MkFiber body p bit table (Reloading (step :: rest) undo view)) | Just (_ ** _) | Nothing = Refl
      childLicenseRequiresEntry protocol ne child parent component cut cursor | Just (MkFiber body p bit table (Reloading (step :: rest) undo view)) | Just (_ ** _) | Just (_ ** _)
          with (registrationYieldTag step)
        childLicenseRequiresEntry protocol ne child parent component cut cursor | Just (MkFiber body p bit table (Reloading (step :: rest) undo view)) | Just (_ ** _) | Just (_ ** _) | Nothing = Refl
        childLicenseRequiresEntry protocol ne child parent component cut cursor | Just (MkFiber body p bit table (Reloading (step :: rest) undo view)) | Just (_ ** _) | Just (_ ** _) | Just _ = Refl

public export
0 NonemptyChildPermit : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (action : Action name key value world error) ->
  ActionCatalogEntries protocol action -> Type
NonemptyChildPermit protocol (OInsert _ (ChildOf _) _) allowed = Not (allowed = [])
NonemptyChildPermit _ _ _ = Unit

private
0 childPermitReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) ->
  (action : Action name key value world error) -> (cut : SystemState name key value world error) ->
  (cursor : LiteralCursors ne cut) -> (entries : ActionCatalogEntries protocol action) ->
  isJust (checkActionLicense protocol ne action cut cursor entries) = True -> NonemptyChildPermit protocol action entries
childPermitReadback protocol ne (OInsert child (ChildOf parent) component) cut cursor [] accepted = \Refl =>
  absurd (trans (sym (childLicenseRequiresEntry protocol ne child parent component cut cursor)) accepted)
childPermitReadback protocol ne (OInsert child (ChildOf parent) component) cut cursor (_ :: _) accepted = \Refl impossible
childPermitReadback protocol ne (OInsert _ Root _) _ _ _ _ = ()
childPermitReadback protocol ne (ORetire _) _ _ _ _ = ()
childPermitReadback protocol ne (ORemove _) _ _ _ _ = ()
childPermitReadback protocol ne (LBegin _) _ _ _ _ = ()
childPermitReadback protocol ne (LAdvance _) _ _ _ _ = ()
childPermitReadback protocol ne (LDivert _) _ _ _ _ = ()
childPermitReadback protocol ne (LLeave _) _ _ _ _ = ()
childPermitReadback protocol ne (LUnload _) _ _ _ _ = ()

public export
0 WordAllChildPermits : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (actions : List (Action name key value world error)) ->
  WordCatalogEntries protocol actions -> Type
WordAllChildPermits protocol [] _ = Unit
WordAllChildPermits protocol (head :: rest) (first, later) = (NonemptyChildPermit protocol head first, WordAllChildPermits protocol rest later)

private
0 spinePermitReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, end : SystemState name key value world error} ->
  {actions : List (Action name key value world error)} -> {trace : Transitions initial end} ->
  (protocol : RegistrationProtocol key value world error) -> (tape : CanonicalWord ne ke actions trace) ->
  (entries : WordCatalogEntries protocol actions) -> (cursor : LiteralCursors ne initial) ->
  isJust (checkLicensedSpine protocol tape entries cursor) = True -> WordAllChildPermits protocol actions entries
spinePermitReadback protocol WordEnd entries cursor accepted = ()
spinePermitReadback {ne} {ke} {initial} protocol (WordStep {middle} action tag checked tape later) (entries, entriesLater) cursor accepted
    with (decEq (cursorSafeLabel action tag) True)
  spinePermitReadback protocol (WordStep action tag checked tape later) (entries, entriesLater) cursor Refl | No _ impossible
  spinePermitReadback {ne} {ke} {initial} protocol (WordStep {middle} action tag checked tape later) (entries, entriesLater) cursor accepted | Yes safe
      with (checkActionLicense protocol ne action initial cursor entries) proof licensed
    spinePermitReadback protocol (WordStep action tag checked tape later) (entries, entriesLater) cursor Refl | Yes safe | Nothing impossible
    spinePermitReadback {ne} {ke} {initial} protocol (WordStep {middle} action tag checked tape later) (entries, entriesLater) cursor accepted | Yes safe | Just license
        with (checkLicensedSpine protocol later entriesLater (literalCursorsStep ne ke action tag initial middle checked safe cursor)) proof restLicensed
      spinePermitReadback protocol (WordStep action tag checked tape later) (entries, entriesLater) cursor Refl | Yes safe | Just license | Nothing impossible
      spinePermitReadback {ne} {ke} {initial} protocol (WordStep {middle} action tag checked tape later) (entries, entriesLater) cursor accepted | Yes safe | Just license | Just _ =
        (childPermitReadback protocol ne action initial cursor entries (cong isJust licensed),
         spinePermitReadback protocol later entriesLater (literalCursorsStep ne ke action tag initial middle checked safe cursor)
           (cong isJust restLicensed))

||| Success of the actual catalogue recheck covers every generated
||| occurrence in the candidate word, not merely one representative label.
export
0 checkWordDisciplineChildPermits : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, end : SystemState name key value world error} ->
  {actions : List (Action name key value world error)} -> {trace : Transitions initial end} ->
  (protocol : RegistrationProtocol key value world error) -> (tape : CanonicalWord ne ke actions trace) ->
  (empty : bindings (registry initial) = []) -> (entries : WordCatalogEntries protocol actions) ->
  isJust (checkWordDiscipline protocol tape empty entries) = True -> WordAllChildPermits protocol actions entries
checkWordDisciplineChildPermits {ne} {initial} protocol tape empty entries accepted with
    (checkLicensedSpine protocol tape entries (literalCursorsEmpty ne initial empty)) proof exact
  checkWordDisciplineChildPermits protocol tape empty entries Refl | Nothing impossible
  checkWordDisciplineChildPermits {ne} {initial} protocol tape empty entries _ | Just _ =
    spinePermitReadback protocol tape entries (literalCursorsEmpty ne initial empty) (cong isJust exact)

private
0 readEntrySound : {key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {component : Component key value world error} ->
  (tag : Nat) -> (entries : List (CatalogEntry protocol component)) ->
  isJust (readEntry tag entries) = True -> Elem tag (map catalogTag entries)
readEntrySound tag [] Refl impossible
readEntrySound tag (MkCatalogEntry first known :: rest) accepts with (decEq first tag)
  readEntrySound tag (MkCatalogEntry tag known :: rest) accepts | Yes Refl = Here
  readEntrySound tag (MkCatalogEntry first known :: rest) accepts | No _ = There (readEntrySound tag rest accepts)

private
0 checkActionLicenseApproves : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) ->
  (action : Action name key value world error) -> (cut : SystemState name key value world error) ->
  (cursor : LiteralCursors ne cut) -> (entries : ActionCatalogEntries protocol action) ->
  isJust (checkActionLicense protocol ne action cut cursor entries) = True ->
  (actual : RegistrationStepProvenance protocol ne action cut ** ActualTagApproved protocol ne action {cut} entries actual)
checkActionLicenseApproves protocol ne (OInsert child (ChildOf parent) component) cut cursor entries accepted with (lookupFiber @{ne} parent (registry cut)) proof found
  checkActionLicenseApproves protocol ne (OInsert child (ChildOf parent) component) cut cursor entries Refl | Nothing impossible
  checkActionLicenseApproves protocol ne (OInsert child (ChildOf parent) component) cut cursor entries Refl | Just (MkFiber _ _ _ _ (Inactive _)) impossible
  checkActionLicenseApproves protocol ne (OInsert child (ChildOf parent) component) cut cursor entries Refl | Just (MkFiber _ _ _ _ (Reloading [] _ _)) impossible
  checkActionLicenseApproves protocol ne (OInsert child (ChildOf parent) component) cut cursor entries Refl | Just (MkFiber _ _ _ _ (Active _ _)) impossible
  checkActionLicenseApproves protocol ne (OInsert child (ChildOf parent) component) cut cursor entries Refl | Just (MkFiber _ _ _ _ (Unloading _ _ _)) impossible
  checkActionLicenseApproves protocol ne (OInsert child (ChildOf parent) component) cut cursor entries accepted | Just (MkFiber body p bit table (Reloading (stage :: rest) undo view)) with (readRank protocol body)
    checkActionLicenseApproves protocol ne (OInsert child (ChildOf parent) component) cut cursor entries Refl | Just (MkFiber body p bit table (Reloading (stage :: rest) undo view)) | Nothing impossible
    checkActionLicenseApproves protocol ne (OInsert child (ChildOf parent) component) cut cursor entries accepted | Just (MkFiber body p bit table (Reloading (stage :: rest) undo view)) | Just (parentRank ** parentRanked) with (readRank protocol component)
      checkActionLicenseApproves protocol ne (OInsert child (ChildOf parent) component) cut cursor entries Refl | Just (MkFiber body p bit table (Reloading (stage :: rest) undo view)) | Just (parentRank ** parentRanked) | Nothing impossible
      checkActionLicenseApproves protocol ne (OInsert child (ChildOf parent) component) cut cursor entries accepted | Just (MkFiber body p bit table (Reloading (stage :: rest) undo view)) | Just (parentRank ** parentRanked) | Just (childRank ** childRanked)
          with (registrationYieldTag stage) proof tagged
        checkActionLicenseApproves protocol ne (OInsert child (ChildOf parent) component) cut cursor entries Refl | Just (MkFiber body p bit table (Reloading (stage :: rest) undo view)) | Just (parentRank ** parentRanked) | Just (childRank ** childRanked) | Nothing impossible
        checkActionLicenseApproves protocol ne (OInsert child (ChildOf parent) component) cut cursor entries accepted | Just (MkFiber body p bit table (Reloading (stage :: rest) undo view)) | Just (parentRank ** parentRanked) | Just (childRank ** childRanked) | Just tag
            with (readEntry tag entries) proof entry
          checkActionLicenseApproves protocol ne (OInsert child (ChildOf parent) component) cut cursor entries Refl | Just (MkFiber body p bit table (Reloading (stage :: rest) undo view)) | Just (parentRank ** parentRanked) | Just (childRank ** childRanked) | Just tag | Nothing impossible
          checkActionLicenseApproves protocol ne (OInsert child (ChildOf parent) component) cut cursor entries accepted | Just (MkFiber body p bit table (Reloading (stage :: rest) undo view)) | Just (parentRank ** parentRanked) | Just (childRank ** childRanked) | Just tag | Just cataloged =
            (MkParentRegistrationYield (MkFiber body p bit table (Reloading (stage :: rest) undo view))
              found stage rest undo view Refl
              (reloadHeadMember (literalSuffix (cursor parent (MkFiber body p bit table (Reloading (stage :: rest) undo view)) found)))
              parentRank childRank parentRanked childRanked tag tagged cataloged ** readEntrySound tag entries (cong isJust entry))
checkActionLicenseApproves protocol ne (OInsert owner Root component) cut cursor entries accepted =
  case justReadback (readRank protocol component) accepted of (actual ** _) => (actual ** ())
checkActionLicenseApproves protocol ne (ORetire _) cut cursor entries accepted = (() ** ())
checkActionLicenseApproves protocol ne (ORemove _) cut cursor entries accepted = (() ** ())
checkActionLicenseApproves protocol ne (LBegin _) cut cursor entries accepted = (() ** ())
checkActionLicenseApproves protocol ne (LAdvance _) cut cursor entries accepted = (() ** ())
checkActionLicenseApproves protocol ne (LDivert _) cut cursor entries accepted = (() ** ())
checkActionLicenseApproves protocol ne (LLeave _) cut cursor entries accepted = (() ** ())
checkActionLicenseApproves protocol ne (LUnload _) cut cursor entries accepted = (() ** ())

private
0 spineApproves : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, end : SystemState name key value world error} ->
  {actions : List (Action name key value world error)} -> {trace : Transitions initial end} ->
  (protocol : RegistrationProtocol key value world error) -> (tape : CanonicalWord ne ke actions trace) ->
  (entries : WordCatalogEntries protocol actions) -> (cursor : LiteralCursors ne initial) ->
  isJust (checkLicensedSpine protocol tape entries cursor) = True -> WordTagsApproved protocol tape entries
spineApproves protocol WordEnd entries cursor accepted = ()
spineApproves {ne} {ke} {initial} protocol (WordStep {middle} action tag checked tape later) (entries, entriesLater) cursor accepted
    with (decEq (cursorSafeLabel action tag) True)
  spineApproves protocol (WordStep action tag checked tape later) (entries, entriesLater) cursor Refl | No _ impossible
  spineApproves {ne} {ke} {initial} protocol (WordStep {middle} action tag checked tape later) (entries, entriesLater) cursor accepted | Yes safe
      with (checkActionLicense protocol ne action initial cursor entries) proof licensed
    spineApproves protocol (WordStep action tag checked tape later) (entries, entriesLater) cursor Refl | Yes safe | Nothing impossible
    spineApproves protocol (WordStep action tag checked tape later) (entries, entriesLater) cursor accepted | Yes safe | Just license
        with (checkLicensedSpine protocol later entriesLater (literalCursorsStep ne ke action tag initial middle checked safe cursor)) proof restLicensed
      spineApproves protocol (WordStep action tag checked tape later) (entries, entriesLater) cursor Refl | Yes safe | Just license | Nothing impossible
      spineApproves protocol (WordStep action tag checked tape later) (entries, entriesLater) cursor accepted | Yes safe | Just license | Just _ =
        case checkActionLicenseApproves protocol ne action initial cursor entries (cong isJust licensed) of
          (actual ** approved) => (actual ** (approved,
            spineApproves protocol later entriesLater (literalCursorsStep ne ke action tag initial middle checked safe cursor) (cong isJust restLicensed)))

||| Read back the exact permitted tag at each actual checked registration cut.
export
0 checkWordDisciplineApproves : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, end : SystemState name key value world error} ->
  {actions : List (Action name key value world error)} -> {trace : Transitions initial end} ->
  (protocol : RegistrationProtocol key value world error) -> (tape : CanonicalWord ne ke actions trace) ->
  (empty : bindings (registry initial) = []) -> (entries : WordCatalogEntries protocol actions) ->
  isJust (checkWordDiscipline protocol tape empty entries) = True -> WordTagsApproved protocol tape entries
checkWordDisciplineApproves {ne} {initial} protocol tape empty entries accepted with
    (checkLicensedSpine protocol tape entries (literalCursorsEmpty ne initial empty)) proof exact
  checkWordDisciplineApproves protocol tape empty entries Refl | Nothing impossible
  checkWordDisciplineApproves {ne} {initial} protocol tape empty entries _ | Just _ =
    spineApproves protocol tape entries (literalCursorsEmpty ne initial empty) (cong isJust exact)
