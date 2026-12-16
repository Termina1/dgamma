module DGamma.L2R63ObserveOpeningView

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Read the view from the real Begin, not a caller-selected view. A
||| missing view contradicts success at this exact fresh owner's entry.
export
0 observeOpeningView : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (component : Component key value world error) -> (parent : Parent name) ->
  (source, opened : SystemState name key value world error) ->
  (0 occupied : lookupFiber @{ne} actor (registry source) = Just (freshFiber component parent)) ->
  (0 began : checkedApplyAction @{ne} @{ke} (LBegin actor) source = Just (LBeginTag, opened)) ->
  (view : View name (dependencies (componentDependencies component)) **
    resolveView @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies component)) (registry source) = Just view)
observeOpeningView {name} {key} {value} {world} {error} ne ke actor component parent source opened occupied began =
  observed (resolveView @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies component)) (registry source)) Refl
  where
    0 observed : (seen : Maybe (View name (dependencies (componentDependencies component)))) ->
      (0 exact : resolveView @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies component)) (registry source) = seen) ->
      (view : View name (dependencies (componentDependencies component)) **
        resolveView @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies component)) (registry source) = Just view)
    observed (Just view) exact = (view ** exact)
    observed Nothing exact = absurd (nothingIsNotJust (trans (sym noBegin)
      (checkedActionProjects ne ke (LBegin actor) source opened LBeginTag began)))
      where
        0 noBegin : applyAction @{ne} @{ke} (LBegin actor) source = Nothing
        noBegin = rewrite occupied in rewrite exact in Refl
