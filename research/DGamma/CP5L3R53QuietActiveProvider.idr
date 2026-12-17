module DGamma.CP5L3R53QuietActiveProvider

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R52QuietStableActive
import DGamma.CP5L3R53OwnedProviderRead
import Decidable.Equality

%default total
%unbound_implicits off

||| Expose the successful quiet provider's literal Active row and the
||| demanded value in exactly that row's owned table.
public export
0 l3r53QuietActiveProvider :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {provider : name} ->
  {wanted : key} -> {provided : value wanted} ->
  {state : SystemState name key value world error} ->
  (snapshot : StableProviderValue name key world error value nameEq keyEq provider wanted provided state) ->
  quiet @{nameEq} @{keyEq} state = True ->
  (component : Component key value world error ** parent : Parent name ** bit : Bool **
    table : OwnedTable key value (componentProvisions component) **
    undo : (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) **
    view : View name (dependencies (componentDependencies component)) **
    ( stableValueFiber snapshot = MkFiber component parent bit table (Active undo view),
      lookupFiber @{nameEq} provider (registry state) = Just (MkFiber component parent bit table (Active undo view)),
      lookupBinding @{keyEq} wanted (ownedValues table) = Just provided ))
l3r53QuietActiveProvider {name} {key} {world} {error} {value} {nameEq} {keyEq} {provider} {wanted} {provided} {state}
    snapshot atQuiet =
  readCell (stableValueFiber snapshot) Refl (stableValueFound snapshot)
    (l3r52QuietStableActive nameEq keyEq state atQuiet provider (stableValueFiber snapshot)
      (stableValueFound snapshot) (stableValueLifecycle snapshot))
  where
    0 readCell : (cell : Fiber name key value world error) -> stableValueFiber snapshot = cell ->
      lookupFiber @{nameEq} provider (registry state) = Just cell ->
      isActive (fiberLifecycle cell) = True ->
      (component : Component key value world error ** parent : Parent name ** bit : Bool **
        table : OwnedTable key value (componentProvisions component) **
        undo : (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) **
        view : View name (dependencies (componentDependencies component)) **
        ( stableValueFiber snapshot = MkFiber component parent bit table (Active undo view),
          lookupFiber @{nameEq} provider (registry state) = Just (MkFiber component parent bit table (Active undo view)),
          lookupBinding @{keyEq} wanted (ownedValues table) = Just provided ))
    readCell cell@(MkFiber component parent bit table (Active undo view)) same found _ =
      (component ** parent ** bit ** table ** undo ** view **
        (same, found, trans (sym (l3r53OwnedProviderRead nameEq keyEq provider wanted state cell found))
          (stableValuePresent snapshot)))
    readCell (MkFiber _ _ _ _ (Inactive _)) _ _ active = case active of Refl impossible
    readCell (MkFiber _ _ _ _ (Reloading _ _ _)) _ _ active = case active of Refl impossible
    readCell (MkFiber _ _ _ _ (Unloading _ _ _)) _ _ active = case active of Refl impossible
