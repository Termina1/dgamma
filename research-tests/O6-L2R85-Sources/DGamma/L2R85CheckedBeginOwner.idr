module DGamma.L2R85CheckedBeginOwner

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Only a real checked Begin can eliminate the absent-owner alternative.
export
0 checkedBeginOwner : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (a, b : SystemState name key value world error) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (LBegin actor) a = Just (LBeginTag, b)) ->
  (row : Fiber name key value world error **
    lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry a) = Just row)
checkedBeginOwner {name} {key} {world} {error} {value} ne ke actor a b checked =
  observe (lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry a)) Refl
  where
    0 observe : (seen : Maybe (Fiber name key value world error)) ->
      (0 read : lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry a) = seen) ->
      (row : Fiber name key value world error **
        lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry a) = Just row)
    observe (Just row) read = (row ** read)
    observe Nothing read = absurd (trans (sym refused)
      (checkedActionProjects ne ke (LBegin actor) a b LBeginTag checked))
      where
        0 refused : applyAction @{ne} @{ke} {name} {key} {world} {error} {value} (LBegin actor) a = Nothing
        refused = rewrite read in Refl
