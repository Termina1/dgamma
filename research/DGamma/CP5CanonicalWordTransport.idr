module DGamma.CP5CanonicalWordTransport

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalNameTransport
import DGamma.CP5CanonicalRuleTransport
import DGamma.CP5CanonicalStableRenaming
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total

private
0 quietFiberImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) -> (fiber : Fiber name key value world error) ->
  (left, right : Registry name key value world error) -> RegistryImage {name} {key} {world} {error} {value} move left right ->
  quietFiber @{ne} @{ke} (transportFiber move fiber) right = quietFiber @{ne} @{ke} fiber left
quietFiberImage ne ke move (MkFiber component parent bit table (Inactive (Just outcome))) left right rows = Refl
quietFiberImage ne ke move (MkFiber component parent bit table (Reloading rest undo view)) left right rows = Refl
quietFiberImage ne ke move (MkFiber component parent bit table (Unloading undo view outcome)) left right rows = Refl
quietFiberImage {name} {key} {world} {error} {value} ne ke move (MkFiber component parent bit table (Inactive Nothing)) left right rows =
  trans (cong isNothing (targetImage {name} {key} {world} {error} {value} ne ke move component parent bit table (Inactive Nothing) left right rows))
    (commute (targetFiber @{ne} @{ke} (MkFiber component parent bit table (Inactive Nothing)) left))
  where
    0 commute : {deps : List key} -> (seen : Maybe (View name deps)) -> isNothing (map (transportView move) seen) = isNothing seen
    commute Nothing = Refl
    commute (Just _) = Refl
quietFiberImage {name} {key} {world} {error} {value} ne ke move (MkFiber component parent bit table (Active undo view)) left right rows =
  trans (cong (\target => targetMatches @{ne} target (transportView move view))
    (targetImage {name} {key} {world} {error} {value} ne ke move component parent bit table (Active undo view) left right rows))
    (targetMatchesImage ne move view (targetFiber @{ne} @{ke} (MkFiber component parent bit table (Active undo view)) left))

export
0 quietImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) ->
  (left, right : SystemState name key value world error) -> StateImage move left right ->
  quiet @{ne} @{ke} right = quiet @{ne} @{ke} left
quietImage {name} {key} {world} {error} {value} ne ke move left right (_, rows) =
  trans (cong (allRecursive (quietEntryFor {value} {world} {error} @{ne} @{ke} (registry right))) rows) (fold (bindings (registry left)))
  where
    0 fold : (entries : List (Binding name (FiberAt name key value world error))) ->
      allRecursive (quietEntryFor {value} {world} {error} @{ne} @{ke} (registry right))
        (map (transportEntry {name} {key} {world} {error} {value} move) entries) =
      allRecursive (quietEntryFor {value} {world} {error} @{ne} @{ke} (registry left)) entries
    fold [] = Refl
    fold (Bind owner fiber :: rest) = cong2 (\a, b => a && b)
      (quietFiberImage ne ke move fiber (registry left) (registry right) rows) (fold rest)

private
0 healthyFiberImage : (move : NameBijection name) -> (fiber : Fiber name key value world error) ->
  fiberNotFailed (transportFiber move fiber) = fiberNotFailed fiber
healthyFiberImage move (MkFiber _ _ _ _ (Inactive (Just _))) = Refl
healthyFiberImage move (MkFiber _ _ _ _ (Inactive Nothing)) = Refl
healthyFiberImage move (MkFiber _ _ _ _ (Reloading _ _ _)) = Refl
healthyFiberImage move (MkFiber _ _ _ _ (Active _ _)) = Refl
healthyFiberImage move (MkFiber _ _ _ _ (Unloading _ _ _)) = Refl

export
0 healthyImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (move : NameBijection name) -> (left, right : SystemState name key value world error) -> StateImage move left right ->
  noFailedFibers right = noFailedFibers left
healthyImage {name} {key} {world} {error} {value} move left right (_, rows) =
  trans (cong (allList (notFailedEntry {name} {key} {world} {error} {value})) rows) (fold (bindings (registry left)))
  where
    0 fold : (entries : List (Binding name (FiberAt name key value world error))) ->
      allList (notFailedEntry {name} {key} {world} {error} {value}) (map (transportEntry {name} {key} {world} {error} {value} move) entries) =
      allList (notFailedEntry {name} {key} {world} {error} {value}) entries
    fold [] = Refl
    fold (Bind owner fiber :: rest) = cong2 (\a, b => a && b) (healthyFiberImage move fiber) (fold rest)

export
0 actionOwnerImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (move : NameBijection name) -> (action : Action name key value world error) ->
  actionOwner (renamedGuardAction move action) = renameForward move (actionOwner action)
actionOwnerImage move (OInsert _ Root _) = Refl
actionOwnerImage move (OInsert _ (ChildOf _) _) = Refl
actionOwnerImage move (ORetire _) = Refl
actionOwnerImage move (ORemove _) = Refl
actionOwnerImage move (LBegin _) = Refl
actionOwnerImage move (LAdvance _) = Refl
actionOwnerImage move (LDivert _) = Refl
actionOwnerImage move (LLeave _) = Refl
actionOwnerImage move (LUnload _) = Refl

private
0 boundaryImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) -> (owner : name) ->
  (left, right : SystemState name key value world error) -> StateImage move left right ->
  ((cell : Fiber name key value world error) -> lookupFiber @{ne} owner (registry left) = Just cell ->
    isActive (fiberLifecycle cell) = True -> ActiveFiberProvidesAll ke cell) ->
  (cell : Fiber name key value world error) -> lookupFiber @{ne} (renameForward move owner) (registry right) = Just cell ->
  isActive (fiberLifecycle cell) = True -> ActiveFiberProvidesAll ke cell
boundaryImage {name} {key} {world} {error} {value} ne ke move owner left right (_, rows) provisionOK cell observed active =
  inspect (lookupFiber {key} {value} {world} {error} @{ne} owner (registry left)) Refl
    (trans (sym (lookupImage {name} {key} {world} {error} {value} ne move owner (registry left) (registry right) rows)) observed)
  where
    0 inspect : (seen : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} owner (registry left) = seen ->
      map (transportFiber move) seen = Just cell -> ActiveFiberProvidesAll ke cell
    inspect Nothing _ rejected = void (nothingIsNotJust rejected)
    inspect (Just (MkFiber component parent bit table life)) found exact = case justInjective exact of
      Refl => provisionOK (MkFiber component parent bit table life) found (trans (sym (activeImage move life)) active)

||| The name map acts only on the action index of a catalogue permit.
||| Components and typed catalogue entries, including their tags, stay literal.
public export
0 renamedActionCatalogue : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (move : NameBijection name) ->
  (action : Action name key value world error) -> ActionCatalogEntries protocol action ->
  ActionCatalogEntries protocol (renamedGuardAction move action)
renamedActionCatalogue move (OInsert _ Root _) entries = entries
renamedActionCatalogue move (OInsert _ (ChildOf _) _) entries = entries
renamedActionCatalogue move (ORetire _) entries = entries
renamedActionCatalogue move (ORemove _) entries = entries
renamedActionCatalogue move (LBegin _) entries = entries
renamedActionCatalogue move (LAdvance _) entries = entries
renamedActionCatalogue move (LDivert _) entries = entries
renamedActionCatalogue move (LLeave _) entries = entries
renamedActionCatalogue move (LUnload _) entries = entries

public export
0 renamedWordCatalogue : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (move : NameBijection name) ->
  (actions : List (Action name key value world error)) -> WordCatalogEntries protocol actions ->
  WordCatalogEntries protocol (map (renamedGuardAction move) actions)
renamedWordCatalogue move [] entries = entries
renamedWordCatalogue {protocol} move (action :: actions) (head, rest) =
  (renamedActionCatalogue {protocol} move action head, renamedWordCatalogue {protocol} move actions rest)

private
0 childYieldImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) -> (move : NameBijection name) ->
  (parent : name) -> (child : Component key value world error) ->
  (left, right : SystemState name key value world error) -> StateImage move left right ->
  (actual : ParentRegistrationYield protocol ne parent child left) ->
  (licensed : ParentRegistrationYield protocol ne (renameForward move parent) child right ** yieldTag licensed = yieldTag actual)
childYieldImage {name} {key} {world} {error} {value} protocol ne move parent child left right (_, rows)
    (MkParentRegistrationYield (MkFiber body ref bit table life) found stage rest undo view phase belongs pr cr pRank cRank tag tagged catalog) =
  case phase of
    Refl => (MkParentRegistrationYield (MkFiber body (transportParent move ref) bit table (Reloading (stage :: rest) undo (transportView move view)))
      (trans (lookupImage {name} {key} {world} {error} {value} ne move parent (registry left) (registry right) rows)
        (cong (map (transportFiber move)) found)) stage rest undo (transportView move view) Refl belongs pr cr pRank cRank tag tagged catalog ** Refl)

private
0 approvedLicenseImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) -> (move : NameBijection name) ->
  (action : Action name key value world error) ->
  (left, right : SystemState name key value world error) -> StateImage move left right ->
  (entries : ActionCatalogEntries protocol action) ->
  (actual : RegistrationStepProvenance protocol ne action left ** ActualTagApproved protocol ne action {cut = left} entries actual) ->
  (peer : RegistrationStepProvenance protocol ne (renamedGuardAction move action) right **
    ActualTagApproved protocol ne (renamedGuardAction move action) {cut = right} (renamedActionCatalogue {protocol} move action entries) peer)
approvedLicenseImage protocol ne move (OInsert _ Root _) left right image entries (rank ** _) = (rank ** ())
approvedLicenseImage protocol ne move (OInsert _ (ChildOf parent) child) left right image entries (actual ** permits) =
  case childYieldImage protocol ne move parent child left right image actual of
    (peer ** tagSame) => (peer ** rewrite tagSame in permits)
approvedLicenseImage protocol ne move (ORetire _) left right image entries _ = (() ** ())
approvedLicenseImage protocol ne move (ORemove _) left right image entries _ = (() ** ())
approvedLicenseImage protocol ne move (LBegin _) left right image entries _ = (() ** ())
approvedLicenseImage protocol ne move (LAdvance _) left right image entries _ = (() ** ())
approvedLicenseImage protocol ne move (LDivert _) left right image entries _ = (() ** ())
approvedLicenseImage protocol ne move (LLeave _) left right image entries _ = (() ** ())
approvedLicenseImage protocol ne move (LUnload _) left right image entries _ = (() ** ())

private
0 safeClosingAction : (action : Action name key value world error) -> (tag : RuleTag) ->
  cursorSafeLabel action tag = True -> ClosingAction action
safeClosingAction (OInsert _ _ _) _ _ = ClosingInsert
safeClosingAction (ORetire _) _ _ = ClosingRetire
safeClosingAction (ORemove _) _ _ = ClosingRemove
safeClosingAction (LBegin _) _ _ = ClosingBegin
safeClosingAction (LAdvance _) _ _ = ClosingAdvance
safeClosingAction (LDivert _) _ Refl impossible
safeClosingAction (LLeave _) _ Refl impossible
safeClosingAction (LUnload _) _ Refl impossible

private
0 cursorSafeImage : (move : NameBijection name) -> (action : Action name key value world error) -> (tag : RuleTag) ->
  cursorSafeLabel (renamedGuardAction move action) tag = cursorSafeLabel action tag
cursorSafeImage move (OInsert _ Root _) _ = Refl
cursorSafeImage move (OInsert _ (ChildOf _) _) _ = Refl
cursorSafeImage move (ORetire _) _ = Refl
cursorSafeImage move (ORemove _) _ = Refl
cursorSafeImage move (LBegin _) _ = Refl
cursorSafeImage move (LAdvance _) OInsertTag = Refl
cursorSafeImage move (LAdvance _) ORetireTag = Refl
cursorSafeImage move (LAdvance _) ORemoveTag = Refl
cursorSafeImage move (LAdvance _) LBeginTag = Refl
cursorSafeImage move (LAdvance _) LIterTag = Refl
cursorSafeImage move (LAdvance _) LFinishTag = Refl
cursorSafeImage move (LAdvance _) LDivertTag = Refl
cursorSafeImage move (LAdvance _) LRaiseTag = Refl
cursorSafeImage move (LAdvance _) LLeaveTag = Refl
cursorSafeImage move (LAdvance _) LUnloadTag = Refl
cursorSafeImage move (LDivert _) _ = Refl
cursorSafeImage move (LLeave _) _ = Refl
cursorSafeImage move (LUnload _) _ = Refl

||| Recursively transport the already accepted word without reusing any
||| acceptance claim in the target namespace. Tags, actual catalogue yields
||| and exact provision-totality checks all follow the transported cuts.
export
0 closingWordImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {left, end : SystemState name key value world error} ->
  {actions : List (Action name key value world error)} -> {trace : Transitions left end} ->
  (protocol : RegistrationProtocol key value world error) -> (move : NameBijection name) ->
  (right : SystemState name key value world error) -> StateImage move left right -> registryWellFormed @{ne} @{ke} right = True ->
  (word : CanonicalWord ne ke actions trace) -> TraceComponentsTotal ne ke trace -> cursorWordSafe word = True ->
  (catalogue : WordCatalogEntries protocol actions) -> WordTagsApproved protocol word catalogue ->
  (target : SystemState name key value world error ** targetTrace : Transitions right target **
    replay : CanonicalWord ne ke (map (renamedGuardAction move) actions) targetTrace **
    (StateImage move end target, TraceComponentsTotal ne ke targetTrace, cursorWordSafe replay = True,
     WordTagsApproved protocol replay (renamedWordCatalogue {protocol} move actions catalogue)))
closingWordImage protocol move right image valid WordEnd TraceComponentsTotalEnd _ catalogue _ =
  (right ** NoTransitions ** WordEnd ** (image, TraceComponentsTotalEnd, Refl, ()))
closingWordImage {name} {key} {world} {error} {value} {ne} {ke} {left} protocol move right image valid
    (WordStep {middle} action tag checked rest next) (TraceComponentsTotalStep _ _ provisionOK tailProvisionOK)
    safe (entries, entriesLater) (actual ** (approved, approvedLater)) =
  case checkedClosingImage ne ke move action (safeClosingAction action tag headSafe) left right middle tag image valid checked of
    (cut ** (fired, imageCut, validCut)) =>
      case closingWordImage protocol move cut imageCut validCut next tailProvisionOK tailSafe entriesLater approvedLater of
        (target ** tailTrace ** tailReplay ** (endImage, totalReplay, tailOK, tagsLater)) =>
          case approvedLicenseImage protocol ne move action left right image entries (actual ** approved) of
            (peer ** permit) =>
              (target ** MoreTransitions (Fired ne ke (renamedGuardAction move action) tag fired) tailTrace **
                WordStep (renamedGuardAction move action) tag fired tailTrace tailReplay **
                (endImage, TraceComponentsTotalStep (Fired ne ke (renamedGuardAction move action) tag fired) tailTrace
                  (transportBoundary cut fired imageCut) totalReplay,
                 (rewrite cursorSafeImage move action tag in rewrite headSafe in tailOK),
                 (peer ** (permit, tagsLater))))
  where
    0 headSafe : cursorSafeLabel action tag = True
    headSafe = boolAndLeft (cursorSafeLabel action tag) (cursorWordSafe next) safe

    0 tailSafe : cursorWordSafe next = True
    tailSafe = boolAndRight (cursorSafeLabel action tag) (cursorWordSafe next) safe

    0 transportBoundary : (cut : SystemState name key value world error) ->
      (0 fired : checkedApplyAction @{ne} @{ke} (renamedGuardAction move action) right = Just (tag, cut)) ->
      StateImage move middle cut -> TransitionComponentTotal ne ke
        (Fired {before = right} {afterState = cut} ne ke (renamedGuardAction move action) tag fired)
    transportBoundary cut fired imageCut = rewrite actionOwnerImage move action in
      boundaryImage ne ke move (actionOwner action) middle cut imageCut provisionOK
