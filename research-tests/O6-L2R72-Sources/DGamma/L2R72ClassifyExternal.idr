module DGamma.L2R72ClassifyExternal

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R72RootRowAtSource

%default total
%unbound_implicits off

||| Reflect CP3's source-aware classifier. A negative decision rules out a
||| RootOrchestrationStep at these very endpoints, not just at a label.
export
0 classifyExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {before, after : SystemState name key value world error} ->
  (edge : Transition before after) -> Dec (RootOrchestrationStep ne edge)
classifyExternal {name} {key} {world} {error} {value} ne {before} edge =
  observed (rootInputAtSource name key world error value ne (transitionAction edge) before) Refl
  where
    0 removeIsRetireTest : (actor : name) ->
      rootInputAtSource name key world error value ne (ORemove actor) before =
      rootInputAtSource name key world error value ne (ORetire actor) before
    removeIsRetireTest actor = rowSeen (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry before)) Refl
      where
        0 rowSeen : (row : Maybe (Fiber name key value world error)) ->
          (0 read : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry before) = row) ->
          rootInputAtSource name key world error value ne (ORemove actor) before =
          rootInputAtSource name key world error value ne (ORetire actor) before
        rowSeen Nothing read = rewrite read in Refl
        rowSeen (Just row) read = parentSeen (fiberParent row) Refl
          where
            0 parentSeen : (parent : Parent name) -> (0 exact : fiberParent row = parent) ->
              rootInputAtSource name key world error value ne (ORemove actor) before =
              rootInputAtSource name key world error value ne (ORetire actor) before
            parentSeen Root exact = rewrite read in rewrite exact in Refl
            parentSeen (ChildOf _) exact = rewrite read in rewrite exact in Refl

    0 fromTrue : {end : SystemState name key value world error} -> (step : Transition before end) ->
      (0 read : rootInputAtSource name key world error value ne (transitionAction step) before = True) ->
      RootOrchestrationStep ne step
    fromTrue (Fired cn ck (OInsert root Root comp) tag fires) read = RootInsertStep Refl
    fromTrue (Fired cn ck (OInsert child (ChildOf parent) comp) tag fires) Refl impossible
    fromTrue (Fired cn ck (ORetire actor) tag fires) read =
      case rootRowAtSource ne actor before read of
        (row ** (found, parent)) => RootRetireStep row found parent Refl
    fromTrue (Fired cn ck (ORemove actor) tag fires) read =
      case rootRowAtSource ne actor before (trans (sym (removeIsRetireTest actor)) read) of
        (row ** (found, parent)) => RootRemoveStep row found parent Refl
    fromTrue (Fired cn ck (LBegin _) tag fires) Refl impossible
    fromTrue (Fired cn ck (LAdvance _) tag fires) Refl impossible
    fromTrue (Fired cn ck (LDivert _) tag fires) Refl impossible
    fromTrue (Fired cn ck (LLeave _) tag fires) Refl impossible
    fromTrue (Fired cn ck (LUnload _) tag fires) Refl impossible

    0 toTrue : RootOrchestrationStep ne edge ->
      rootInputAtSource name key world error value ne (transitionAction edge) before = True
    toTrue (RootInsertStep label) = rewrite label in Refl
    toTrue (RootRetireStep row found parent label) = rewrite label in rewrite found in rewrite parent in Refl
    toTrue (RootRemoveStep row found parent label) = rewrite label in rewrite found in rewrite parent in Refl

    0 observed : (flag : Bool) ->
      (0 read : rootInputAtSource name key world error value ne (transitionAction edge) before = flag) ->
      Dec (RootOrchestrationStep ne edge)
    observed True read = Yes (fromTrue edge read)
    observed False read = No (\ext => absurd (trans (sym read) (toTrue ext)))
