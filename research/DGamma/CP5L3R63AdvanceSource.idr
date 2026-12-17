module DGamma.CP5L3R63AdvanceSource

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A real checked Advance cannot originate at an absent or non-Reloading
||| row. Read its literal program and prior undo from the source registry.
public export
0 l3r63AdvanceSource :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (tag, afterState)) ->
  (component : Component key value world error ** parent : Parent name ** bit : Bool **
    table : OwnedTable key value (componentProvisions component) **
    view : View name (dependencies (componentDependencies component)) **
    remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) **
    prior : (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) **
    lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent bit table (Reloading remaining prior view)))
l3r63AdvanceSource {name} {key} {world} {error} {value} nameEq keyEq actor before afterState tag checked =
  readRow (lookupFiber @{nameEq} actor (registry before)) Refl
  where
    0 reject : applyAction @{nameEq} @{keyEq} (LAdvance actor) before = Nothing -> Void
    reject absent = nothingIsNotJust (trans (sym absent)
      (checkedActionProjects nameEq keyEq (LAdvance actor) before afterState tag checked))

    0 readRow : (observed : Maybe (Fiber name key value world error)) ->
      (0 found : lookupFiber @{nameEq} actor (registry before) = observed) ->
      (component : Component key value world error ** parent : Parent name ** bit : Bool **
        table : OwnedTable key value (componentProvisions component) **
        view : View name (dependencies (componentDependencies component)) **
        remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) **
        prior : (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) **
        lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent bit table (Reloading remaining prior view)))
    readRow Nothing found = void (reject (rewrite found in Refl))
    readRow (Just (MkFiber component parent bit table (Inactive reason))) found = void (reject (rewrite found in Refl))
    readRow (Just (MkFiber component parent bit table (Active prior view))) found = void (reject (rewrite found in Refl))
    readRow (Just (MkFiber component parent bit table (Unloading prior view reason))) found = void (reject (rewrite found in Refl))
    readRow (Just (MkFiber component parent bit table (Reloading remaining prior view))) found =
      (component ** parent ** bit ** table ** view ** remaining ** prior ** found)
