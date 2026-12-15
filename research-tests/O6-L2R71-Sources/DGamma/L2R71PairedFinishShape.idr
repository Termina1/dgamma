module DGamma.L2R71PairedFinishShape

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R15OperationSnapshots
import DGamma.L2R18LifecycleShapes
import DGamma.L2R71FinishPlan
import DGamma.L2R71NativeFinishPlan

%default total
%unbound_implicits off

||| The authentic old Finish determines the shared result; the new checked
||| edge is separately checked and tied to that payload by raw determinism.
||| World changes are retained. The callback sees identical capability,
||| ambient and normalized owner table; nothing is inferred from metadata.
export
0 pairedFinishShape : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (ambient : world) ->
  (oldCells, newCells : Registry name key value world error) -> (row : Fiber name key value world error) ->
  (0 oldFound : lookupFiber @{ne} {name} {key} {world} {error} {value} actor oldCells = Just row) ->
  (0 newFound : lookupFiber @{ne} {name} {key} {world} {error} {value} actor newCells = Just row) ->
  (0 targetFrame : targetFiber @{ne} @{ke} {name} {key} {world} {error} {value} row newCells = targetFiber @{ne} @{ke} {name} {key} {world} {error} {value} row oldCells) ->
  (0 capabilityFrame : (view : View name (dependencies (componentDependencies (fiberComponent row)))) ->
    resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value}
      (dependencies (componentDependencies (fiberComponent row))) view newCells =
    resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value}
      (dependencies (componentDependencies (fiberComponent row))) view oldCells) ->
  (oldEnd, newEnd : SystemState name key value world error) ->
  (0 oldChecked : checkedApplyAction @{ne} @{ke} (LAdvance actor) (MkSystemState ambient oldCells) = Just (LFinishTag, oldEnd)) ->
  (0 newChecked : checkedApplyAction @{ne} @{ke} (LAdvance actor) (MkSystemState ambient newCells) = Just (LFinishTag, newEnd)) ->
  (afterWorld : world ** finished : Fiber name key value world error **
    (NativeActionShape name key world error value ne ke (LAdvance actor) (MkSystemState ambient oldCells) LFinishTag
       (MkRuntimeSnapshot afterWorld (replaceEntries @{ne} actor finished (bindings oldCells))),
     NativeActionShape name key world error value ne ke (LAdvance actor) (MkSystemState ambient newCells) LFinishTag
       (MkRuntimeSnapshot afterWorld (replaceEntries @{ne} actor finished (bindings newCells)))))
pairedFinishShape {name} {key} {world} {error} {value} ne ke actor ambient oldCells newCells row oldFound newFound
    targetFrame capabilityFrame oldEnd newEnd oldChecked newChecked =
  case nativeFinishPlan ne ke actor ambient oldCells row oldEnd oldFound oldChecked of
    EmptyFinishPlan {comp} {parent} {flag} {table} {acc} view matched reached =>
      bundle ambient (MkFiber comp parent flag table (Active acc view)) reached
        (nativeEmptyFinishRawAtFound ne ke actor (MkSystemState ambient newCells)
          (MkFiber comp parent flag table (Reloading [] acc view)) acc view newFound Refl
          (trans (cong (\target => targetMatches @{ne} target view) targetFrame) matched))
    EffectFinishPlan {comp} {parent} {flag} {table} {acc} step view capability result undo resolved ran matched reached =>
      bundle (localWorld result) (MkFiber comp parent flag (localTable result)
        (Active (pushLocalUndo @{ke} (componentProvisions comp) acc undo) view)) reached
        (replayEffect comp parent flag table acc step view capability result undo newFound
          (trans (capabilityFrame view) resolved) ran
          (trans (cong (\target => targetMatches @{ne} target view) targetFrame) matched))
  where
    0 bundle : (afterWorld : world) -> (payload : Fiber name key value world error) ->
      (0 reached : oldEnd = MkSystemState afterWorld (replaceBinding @{ne} actor payload oldCells)) ->
      (0 replayed : applyAction @{ne} @{ke} {name} {key} {world} {error} {value} (LAdvance actor) (MkSystemState ambient newCells) = Just (LFinishTag,
        MkSystemState afterWorld (replaceBinding @{ne} actor payload newCells))) ->
      (nextWorld : world ** finished : Fiber name key value world error **
        (NativeActionShape name key world error value ne ke (LAdvance actor) (MkSystemState ambient oldCells) LFinishTag
           (MkRuntimeSnapshot nextWorld (replaceEntries @{ne} actor finished (bindings oldCells))),
         NativeActionShape name key world error value ne ke (LAdvance actor) (MkSystemState ambient newCells) LFinishTag
           (MkRuntimeSnapshot nextWorld (replaceEntries @{ne} actor finished (bindings newCells)))))
    bundle afterWorld payload reached replayed =
      (afterWorld ** payload **
        (MkNativeActionShape oldEnd oldChecked
          (trans (cong runtimeSnapshot reached) (nativeReplaceSnapshot ne actor payload afterWorld oldCells)),
         MkNativeActionShape newEnd newChecked
          (trans (cong runtimeSnapshot (cong snd (justInjective (trans (sym
            (checkedActionProjects ne ke (LAdvance actor) (MkSystemState ambient newCells) newEnd LFinishTag newChecked)) replayed))))
            (nativeReplaceSnapshot ne actor payload afterWorld newCells))))

    0 replayEffect : (comp : Component key value world error) -> (parent : Parent name) -> (flag : Bool) ->
      (table : OwnedTable key value (componentProvisions comp)) ->
      (acc : LocalState key value world (componentProvisions comp) -> LocalState key value world (componentProvisions comp)) ->
      (step : StepEffect key value world error (dependencies (componentDependencies comp)) (componentProvisions comp)) ->
      (view : View name (dependencies (componentDependencies comp))) ->
      (capability : DepValues key value (dependencies (componentDependencies comp))) ->
      (result : LocalState key value world (componentProvisions comp)) ->
      (undo : LocalState key value world (componentProvisions comp) -> LocalState key value world (componentProvisions comp)) ->
      (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value} actor newCells = Just (MkFiber comp parent flag table (Reloading [step] acc view))) ->
      (0 resolved : resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value}
        (dependencies (componentDependencies comp)) view newCells = Just capability) ->
      (0 ran : runStepEffect step capability
        (MkLocalState ambient (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table))) = Right (result, undo)) ->
      (0 matched : targetMatches @{ne} (targetFiber @{ne} @{ke} {name} {key} {world} {error} {value}
        (MkFiber comp parent flag table (Reloading [step] acc view)) newCells) view = True) ->
      applyAction @{ne} @{ke} {name} {key} {world} {error} {value} (LAdvance actor) (MkSystemState ambient newCells) = Just (LFinishTag,
        MkSystemState (localWorld result) (replaceBinding @{ne} actor (MkFiber comp parent flag (localTable result)
          (Active (pushLocalUndo @{ke} (componentProvisions comp) acc undo) view)) newCells))
    replayEffect comp parent flag table acc step view capability result undo found resolved ran matched =
      rewrite found in rewrite resolved in rewrite ran in rewrite matched in Refl
