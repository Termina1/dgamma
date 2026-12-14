module DGamma.L2R62PrematureAdvanceRejects

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus

%default total
%unbound_implicits off

||| On a reached registry finding a fresh actor, the checked evaluator
||| really refuses a premature advance. This is not a callback failure.
export
0 prematureAdvanceRejects : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (parent : Parent name) -> (comp : Component key value world error) ->
  (state : SystemState name key value world error) ->
  (0 occupied : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry state) = Just (freshFiber comp parent)) ->
  checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (LAdvance actor) state = Nothing
prematureAdvanceRejects {name} {key} {world} {error} {value} ne ke actor parent comp state occupied =
  rewrite raw in Refl
  where
    0 raw : applyAction {name} {key} {world} {error} {value} @{ne} @{ke} (LAdvance actor) state = Nothing
    raw = rewrite occupied in Refl
