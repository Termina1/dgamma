module DGamma.L2R71FinishPlan

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects

%default total
%unbound_implicits off

||| The two native possibilities for LFinish. The effectful case records
||| the exact capability, local result and inverse from the real callback.
public export
data FinishPlan : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (ambient : world) ->
  (cells : Registry name key value world error) -> Fiber name key value world error ->
  SystemState name key value world error -> Type where
  EmptyFinishPlan : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {ambient : world} ->
    {cells : Registry name key value world error} -> {after : SystemState name key value world error} ->
    {comp : Component key value world error} -> {parent : Parent name} -> {flag : Bool} ->
    {table : OwnedTable key value (componentProvisions comp)} ->
    {acc : LocalState key value world (componentProvisions comp) -> LocalState key value world (componentProvisions comp)} ->
    (view : View name (dependencies (componentDependencies comp))) ->
    (0 matched : targetMatches @{ne} (targetFiber @{ne} @{ke}
      (MkFiber comp parent flag table (Reloading [] acc view)) cells) view = True) ->
    (0 reached : after = MkSystemState ambient
      (replaceBinding @{ne} actor (MkFiber comp parent flag table (Active acc view)) cells)) ->
    FinishPlan ne ke actor ambient cells (MkFiber comp parent flag table (Reloading [] acc view)) after
  EffectFinishPlan : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {ambient : world} ->
    {cells : Registry name key value world error} -> {after : SystemState name key value world error} ->
    {comp : Component key value world error} -> {parent : Parent name} -> {flag : Bool} ->
    {table : OwnedTable key value (componentProvisions comp)} ->
    {acc : LocalState key value world (componentProvisions comp) -> LocalState key value world (componentProvisions comp)} ->
    (step : StepEffect key value world error (dependencies (componentDependencies comp)) (componentProvisions comp)) ->
    (view : View name (dependencies (componentDependencies comp))) ->
    (capability : DepValues key value (dependencies (componentDependencies comp))) ->
    (result : LocalState key value world (componentProvisions comp)) ->
    (undo : LocalState key value world (componentProvisions comp) -> LocalState key value world (componentProvisions comp)) ->
    (0 resolved : resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value}
      (dependencies (componentDependencies comp)) view cells = Just capability) ->
    (0 ran : runStepEffect step capability
      (MkLocalState ambient (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table))) = Right (result, undo)) ->
    (0 matched : targetMatches @{ne} (targetFiber @{ne} @{ke}
      (MkFiber comp parent flag table (Reloading [step] acc view)) cells) view = True) ->
    (0 reached : after = MkSystemState (localWorld result)
      (replaceBinding @{ne} actor (MkFiber comp parent flag (localTable result)
        (Active (pushLocalUndo @{ke} (componentProvisions comp) acc undo) view)) cells)) ->
    FinishPlan ne ke actor ambient cells (MkFiber comp parent flag table (Reloading [step] acc view)) after
