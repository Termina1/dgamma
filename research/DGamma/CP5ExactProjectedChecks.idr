module DGamma.CP5ExactProjectedChecks

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedOwn
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP4ParentSafety
import DGamma.CP5ExactProjectedAdvance
import DGamma.Metatheory
import Decidable.Equality
import Data.List.Elem

%default total
%unbound_implicits off

||| Native Begin at the projected dormant row. The next ambient is the
||| projected ambient, not the source's ambient at the historical Begin.
export
0 checkProjectedBegin : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (source : SystemState name key value world error) ->
  (component : Component key value world error) -> (parent : Parent name) ->
  (view : View name (dependencies (componentDependencies component))) ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry source) = Just (MkFiber component parent False emptyOwned (Inactive Nothing)) ->
  resolveView @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies component)) (registry source) = Just view ->
  registryWellFormed @{ne} @{ke} source = True ->
  (next : SystemState name key value world error **
    (checkedApplyAction @{ne} @{ke} (LBegin actor) source = Just (LBeginTag, next),
     lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry next) = Just (MkFiber component parent False emptyOwned
       (Reloading (componentProgram component) id view))))
checkProjectedBegin ne ke actor source component parent view found target valid =
  (_ ** (reachedExactRaw ne ke source _ (LBegin actor) LBeginTag valid (rewrite found in rewrite target in Refl),
    lookupReplacedFiber @{ne} actor (MkFiber component parent False emptyOwned (Inactive Nothing))
      (MkFiber component parent False emptyOwned (Reloading (componentProgram component) id view)) (registry source) found))

||| The literal empty iterator performs its native finishing marker. No
||| total effect callback or equality of accumulator terms is required.
export
0 checkProjectedEmptyFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (source : SystemState name key value world error) ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} -> {view : View name (dependencies (componentDependencies component))} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry source) = Just (MkFiber component parent bit table (Reloading [] undo view)) ->
  targetMatches @{ne} (targetFiber @{ne} @{ke} (MkFiber component parent bit table (Reloading [] undo view)) (registry source)) view = True ->
  registryWellFormed @{ne} @{ke} source = True ->
  (next : SystemState name key value world error **
    (checkedApplyAction @{ne} @{ke} (LAdvance actor) source = Just (LFinishTag, next),
     lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry next) = Just (MkFiber component parent bit table (Active undo view))))
checkProjectedEmptyFinish ne ke actor source {component} {parent} {bit} {table} {view} {undo} found matched valid =
  (_ ** (reachedExactRaw ne ke source _ (LAdvance actor) LFinishTag valid (rewrite found in rewrite matched in Refl),
    lookupReplacedFiber @{ne} actor (MkFiber component parent bit table (Reloading [] undo view))
      (MkFiber component parent bit table (Active undo view)) (registry source) found))

||| Recheck actual control operations from their projected guards. None
||| invokes a detached historical reset; each retains the projected world.
export
0 checkProjectedInsert : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (source : SystemState name key value world error) ->
  (parent : Parent name) -> (component : Component key value world error) ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry source) = Nothing -> parentPresent @{ne} {name} {key} {value} {world} {error} parent (registry source) = True ->
  provisionsDisjointFrom @{ke} {name} {value} {world} {error} (componentProvisions component) (bindings (registry source)) = True ->
  registryWellFormed @{ne} @{ke} source = True ->
  (next : SystemState name key value world error **
    (checkedApplyAction @{ne} @{ke} (OInsert actor parent component) source = Just (OInsertTag, next),
     lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry next) = Just (freshFiber component parent)))
checkProjectedInsert ne ke actor source parent component missing scoped disjoint valid =
  case setFreshFromAbsent ne actor (freshFiber component parent) (registry source) missing of
    (applied ** built) =>
      (MkSystemState (worldState source) (coeffectAfter applied) **
        (reachedExactRaw ne ke source _ (OInsert actor parent component) OInsertTag valid
           (rewrite scoped in rewrite disjoint in rewrite built in Refl),
         rewrite setFreshAfter ne actor (freshFiber component parent) (registry source) applied built in
           lookupInserted @{ne} actor (freshFiber component parent) (registry source)
             (setFreshAbsent ne actor (freshFiber component parent) (registry source) applied built)))

export
0 checkProjectedRetire : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (source : SystemState name key value world error) ->
  (cell : Fiber name key value world error) -> lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry source) = Just cell ->
  registryWellFormed @{ne} @{ke} source = True ->
  (next : SystemState name key value world error **
    (checkedApplyAction @{ne} @{ke} (ORetire actor) source = Just (ORetireTag, next),
     lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry next) = Just (retireFiber cell)))
checkProjectedRetire ne ke actor source cell found valid =
  (_ ** (reachedExactRaw ne ke source _ (ORetire actor) ORetireTag valid (rewrite found in Refl),
    lookupReplacedFiber @{ne} actor cell (retireFiber cell) (registry source) found))

export
0 checkProjectedRemove : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (source : SystemState name key value world error) ->
  (cell : Fiber name key value world error) -> lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry source) = Just cell ->
  retired cell = True -> isInactive (fiberLifecycle cell) = True ->
  hasChild @{ne} {name} {key} {value} {world} {error} actor (registry source) = False -> registryWellFormed @{ne} @{ke} source = True ->
  (next : SystemState name key value world error **
    (checkedApplyAction @{ne} @{ke} (ORemove actor) source = Just (ORemoveTag, next),
     lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry next) = Nothing))
checkProjectedRemove ne ke actor source cell found retired dormant childless valid =
  (MkSystemState (worldState source) (deleteBinding @{ne} actor (registry source)) **
    (reachedExactRaw ne ke source _ (ORemove actor) ORemoveTag valid
      (rewrite found in rewrite retired in rewrite dormant in rewrite childless in Refl),
     lookupDeleteSelf @{ne} actor (registry source)))
