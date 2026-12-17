module DGamma.L2R63SingletonBeginReached

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R18LifecycleShapes
import DGamma.L2R63SingletonOpened

%default total
%unbound_implicits off

||| Read the exact state reached by an actual checked singleton Begin,
||| including its table and installed dependent view.
export
0 singletonBeginReached : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (component : Component key value world error) -> (parent : Parent name) ->
  (source, opened : SystemState name key value world error) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (0 occupied : lookupFiber @{ne} actor (registry source) = Just (freshFiber component parent)) ->
  (0 resolved : resolveView @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies component)) (registry source) = Just view) ->
  (0 began : checkedApplyAction @{ne} @{ke} (LBegin actor) source = Just (LBeginTag, opened)) ->
  opened = MkSystemState (worldState source) (replaceBinding @{ne} actor (singletonOpened component parent view) (registry source))
singletonBeginReached ne ke actor component parent source opened view occupied resolved began =
  cong snd (justInjective (trans (sym (checkedActionProjects ne ke (LBegin actor) source opened LBeginTag began))
    (nativeBeginRawAtFound ne ke actor source (freshFiber component parent) view occupied Refl resolved)))
