module DGamma.CP5SelectedOpenCursor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5L3R51OccursAfterAppend
import DGamma.CP5L3R65ActiveRow
import DGamma.Metatheory
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

export
0 safeWordKeepsInstalled : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, final : SystemState name key value world error} ->
  {tape : Transitions first final} -> {actions : List (Action name key value world error)} ->
  (actor : name) -> (word : CanonicalWord ne ke actions tape) -> cursorWordSafe word = True ->
  installedAt @{ne} actor first = True -> installedAt @{ne} actor final = True
safeWordKeepsInstalled actor WordEnd _ installed = installed
safeWordKeepsInstalled {ne} {ke} {first} actor (WordStep {middle} action tag checked _ tail) safe installed =
  safeWordKeepsInstalled actor tail (boolAndRight (cursorSafeLabel action tag) (cursorWordSafe tail) safe)
    (case installationEvolutionStep ne ke actor action tag first middle checked of
      RemainedInstalled _ remains => remains
      RemainedUninstalled absent _ => void (uninhabited (trans (sym absent) installed))
      OpenedInstallation => snd (snd (lBeginBoundary ne ke actor first middle LBeginTag checked))
      ClosedInstallation => void (uninhabited (boolAndLeft False (cursorWordSafe tail) safe)))

export
0 quietInstalledRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (s : SystemState name key value world error) -> (actor : name) ->
  quiet @{ne} @{ke} s = True -> installedAt @{ne} actor s = True -> L3R65ActiveRow ne s actor
quietInstalledRow {name} {key} {world} {error} {value} ne ke s actor settled live = readFiber (lookupFiber @{ne} actor (registry s)) Refl
  where
    0 seeLife : (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry s) = Just cell ->
      installed (fiberLifecycle cell) = True -> L3R65ActiveRow ne s actor
    seeLife (MkFiber component parent bit table (Active undo view)) seen _ = MkL3R65ActiveRow component parent bit table undo view seen
    seeLife (MkFiber _ _ _ _ (Inactive _)) _ Refl impossible
    seeLife cell@(MkFiber _ _ _ _ (Reloading _ _ _)) seen _ = case quietFiberFromState ne ke s settled actor cell seen of Refl impossible
    seeLife cell@(MkFiber _ _ _ _ (Unloading _ _ _)) seen _ = case quietFiberFromState ne ke s settled actor cell seen of Refl impossible

    0 readFiber : (maybe : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry s) = maybe -> L3R65ActiveRow ne s actor
    readFiber Nothing seen = void (uninhabited (trans (sym (installedAtMissing ne actor s Nothing seen Refl)) live))
    readFiber (Just cell) seen = seeLife cell seen (trans (sym (installedAtFound ne actor s cell seen)) live)

0 quietAfterPhysicalBegin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, final, before, afterState : SystemState name key value world error} ->
  {tape : Transitions first final} -> {actions : List (Action name key value world error)} ->
  (actor : name) -> (word : CanonicalWord ne ke actions tape) -> cursorWordSafe word = True ->
  {hop : Transition before afterState} -> OccursIn hop tape -> transitionAction hop = LBegin actor ->
  installedAt @{ne} actor final = True
quietAfterPhysicalBegin {key} {world} {error} {value} {ne} {ke} {first} actor (WordStep {middle} (LBegin actor) tag checked _ tail) safe OccursHere Refl =
  safeWordKeepsInstalled actor tail (boolAndRight (cursorSafeLabel {key} {world} {error} {value} (LBegin actor) tag) (cursorWordSafe tail) safe)
    (snd (snd (lBeginBoundary ne ke actor first middle tag checked)))
quietAfterPhysicalBegin actor (WordStep action tag checked _ tail) safe (OccursLater later) exact =
  quietAfterPhysicalBegin actor tail (boolAndRight (cursorSafeLabel action tag) (cursorWordSafe tail) safe) later exact
quietAfterPhysicalBegin _ WordEnd _ at _ = void (noOccurrenceInEmpty at)

||| A real Begin must still be Active at a quiet cursor-safe endpoint.
||| Notably this also handles the literal empty program.
export
0 selectedBeginActive : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {actions : List (Action name key value world error)} ->
  (actor : name) -> (word : CanonicalWord ne ke actions tape) -> cursorWordSafe word = True ->
  quiet @{ne} @{ke} final = True -> LocatedActionOccurrence (LBegin actor) tape -> L3R65ActiveRow ne final actor
selectedBeginActive {ne} {ke} {final} {tape} actor word safe settled at = quietInstalledRow ne ke final actor settled
  (quietAfterPhysicalBegin actor word safe
    (replace {p = OccursIn (locatedTransition at)} (actionOccurrenceDecomposition at)
      (l3r51OccursAfterAppend (beforeActionOccurrence at) (MoreTransitions (locatedTransition at) (afterActionOccurrence at)) OccursHere))
    (locatedAction at))
