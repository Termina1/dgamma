module DGamma.L2R24SingletonFinish

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP4ProgressPotential
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R15OperationSnapshots
import DGamma.L2R20DependentLifecycle
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Native payload after the sole successful effect, with its actual local
||| table, captured view and genuine pushed inverse. No quiet/empty-program
||| shortcut and no equality of undo functions is needed.
public export
finishPayloadAfterEffect : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq key -> (fiber : Fiber name key value world error) ->
  (priorUndo : LocalState key value world (componentProvisions (fiberComponent fiber)) ->
    LocalState key value world (componentProvisions (fiberComponent fiber))) ->
  (view : View name (dependencies (componentDependencies (fiberComponent fiber)))) ->
  (after : LocalState key value world (componentProvisions (fiberComponent fiber))) ->
  (undo : LocalState key value world (componentProvisions (fiberComponent fiber)) ->
    LocalState key value world (componentProvisions (fiberComponent fiber))) ->
  Fiber name key value world error
finishPayloadAfterEffect ke fiber priorUndo view after undo = setFiberRuntime fiber (localTable after)
  (Active (pushLocalUndo @{ke} (componentProvisions (fiberComponent fiber)) priorUndo undo) view)

||| The actual one-effect successful LAdvance branch. Its payload depends
||| on the executed result and undo, not on a pre-asserted target shape.
export
0 singletonFinishRaw : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (source : SystemState name key value world error) -> (fiber : Fiber name key value world error) ->
  (step : StepEffect key value world error (dependencies (componentDependencies (fiberComponent fiber)))
    (componentProvisions (fiberComponent fiber))) ->
  (priorUndo : LocalState key value world (componentProvisions (fiberComponent fiber)) ->
    LocalState key value world (componentProvisions (fiberComponent fiber))) ->
  (view : View name (dependencies (componentDependencies (fiberComponent fiber)))) ->
  (caps : DepValues key value (dependencies (componentDependencies (fiberComponent fiber)))) ->
  (after : LocalState key value world (componentProvisions (fiberComponent fiber))) ->
  (undo : LocalState key value world (componentProvisions (fiberComponent fiber)) ->
    LocalState key value world (componentProvisions (fiberComponent fiber))) ->
  (0 actualFiber : lookupFiber @{ne} actor (registry source) = Just fiber) ->
  (0 continuation : fiberLifecycle fiber = Reloading [step] priorUndo view) ->
  (0 actualCaps : resolveCommittedValues @{ne} @{ke} {value} {world} {error}
    (dependencies (componentDependencies (fiberComponent fiber))) view (registry source) = Just caps) ->
  (0 ran : runStepEffect step caps (MkLocalState (worldState source)
    (restrictOwnedPreservingOrder @{ke} (componentProvisions (fiberComponent fiber)) (ownedValues (fiberTable fiber)))) = Right (after, undo)) ->
  (0 matches : targetMatches @{ne} (targetFiber @{ne} @{ke} fiber (registry source)) view = True) ->
  applyAction @{ne} @{ke} (LAdvance actor) source = Just (LFinishTag,
    MkSystemState (localWorld after) (replaceBinding @{ne} actor (finishPayloadAfterEffect ke fiber priorUndo view after undo) (registry source)))
singletonFinishRaw ne ke actor source fiber step priorUndo view caps after undo actualFiber continuation actualCaps ran matches =
  rewrite actualFiber in rewrite continuation in rewrite actualCaps in rewrite ran in rewrite matches in Refl

||| Native shapes on both sides of the actual foreign insertion with one
||| shared effect result. Only the unrelated registry frame can differ.
public export
record SingletonFinishPair (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (actor : name) (resultWorld : world)
  (payload : Fiber name key value world error) (source, afterInsert : SystemState name key value world error) where
  constructor MkSingletonFinishPair
  finishBeforeInsert : NativeActionShape name key world error value ne ke (LAdvance actor) source LFinishTag
    (MkRuntimeSnapshot resultWorld (replaceEntries @{ne} actor payload (bindings (registry source))))
  finishAfterInsert : NativeActionShape name key world error value ne ke (LAdvance actor) afterInsert LFinishTag
    (MkRuntimeSnapshot resultWorld (replaceEntries @{ne} actor payload (bindings (registry afterInsert))))
  0 uninterruptedForeignLookup : (other : name) -> (0 foreign : Not (other = actor)) ->
    lookupFiber {name} {key} {value} {world} {error} @{ne} other (registry (shapeTarget finishAfterInsert)) = lookupFiber {name} {key} {value} {world} {error} @{ne} other (registry afterInsert)

||| General one-program-step guarded Finish across an actual distinct
||| native fresh insertion. Source resolution, source effect success, and
||| actual insertion validity are inputs; both lifecycle checks, the
||| replacement payload with undo, and the foreign lookup frame are outputs.
export
0 effectfulFinishAcrossInsert : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor, inserted : name) ->
  (parent : Parent name) -> (foreignComponent : Component key value world error) ->
  (source, goal : SystemState name key value world error) -> (fiber : Fiber name key value world error) ->
  (step : StepEffect key value world error (dependencies (componentDependencies (fiberComponent fiber)))
    (componentProvisions (fiberComponent fiber))) ->
  (priorUndo : LocalState key value world (componentProvisions (fiberComponent fiber)) ->
    LocalState key value world (componentProvisions (fiberComponent fiber))) ->
  (view : View name (dependencies (componentDependencies (fiberComponent fiber)))) ->
  (caps : DepValues key value (dependencies (componentDependencies (fiberComponent fiber)))) ->
  (after : LocalState key value world (componentProvisions (fiberComponent fiber))) ->
  (undo : LocalState key value world (componentProvisions (fiberComponent fiber)) ->
    LocalState key value world (componentProvisions (fiberComponent fiber))) ->
  (0 separate : Not (actor = inserted)) ->
  (0 valid : registryWellFormed @{ne} @{ke} source = True) ->
  (0 insertion : checkedApplyAction @{ne} @{ke} (OInsert inserted parent foreignComponent) source = Just (OInsertTag, goal)) ->
  (0 actualFiber : lookupFiber @{ne} actor (registry source) = Just fiber) ->
  (0 live : retired fiber = False) -> (0 continuation : fiberLifecycle fiber = Reloading [step] priorUndo view) ->
  (0 resolved : resolveView @{ne} @{ke} {value} {world} {error}
    (dependencies (componentDependencies (fiberComponent fiber))) (registry source) = Just view) ->
  (0 actualCaps : resolveCommittedValues @{ne} @{ke} {value} {world} {error}
    (dependencies (componentDependencies (fiberComponent fiber))) view (registry source) = Just caps) ->
  (0 ran : runStepEffect step caps (MkLocalState (worldState source)
    (restrictOwnedPreservingOrder @{ke} (componentProvisions (fiberComponent fiber)) (ownedValues (fiberTable fiber)))) = Right (after, undo)) ->
  SingletonFinishPair name key world error value ne ke actor (localWorld after) (finishPayloadAfterEffect ke fiber priorUndo view after undo) source goal
effectfulFinishAcrossInsert {name} {key} {world} {error} {value} ne ke actor inserted parent foreignComponent
  (MkSystemState ambient fibers) goal fiber step priorUndo view caps after undo separate valid insertion actualFiber live continuation resolved actualCaps ran =
  case foreignInsertPlanView ne ke inserted parent foreignComponent ambient fibers OInsertTag goal
    (checkedActionProjects ne ke (OInsert inserted parent foreignComponent) (MkSystemState ambient fibers) goal OInsertTag insertion) of
    MkForeignInsertPlanView absent guards => finish absent insertion
  where
    0 finish : (0 absent : lookupFiber {name} {key} {value} {world} {error} @{ne} inserted fibers = Nothing) ->
      (0 ins : checkedApplyAction @{ne} @{ke} (OInsert inserted parent foreignComponent) (MkSystemState ambient fibers) = Just (OInsertTag,
        MkSystemState ambient (insertBinding @{ne} inserted (freshFiber foreignComponent parent) fibers absent))) ->
      SingletonFinishPair name key world error value ne ke actor (localWorld after) (finishPayloadAfterEffect ke fiber priorUndo view after undo)
        (MkSystemState ambient fibers) (MkSystemState ambient (insertBinding @{ne} inserted (freshFiber foreignComponent parent) fibers absent))
    finish absent ins = MkSingletonFinishPair (leg old valid actualFiber resolved actualCaps)
      (leg fresh (checkedActionTargetValid ne ke (OInsert inserted parent foreignComponent) (MkSystemState ambient fibers)
        (MkSystemState ambient fresh) OInsertTag ins)
        (trans (lookupInsertOther @{ne} actor inserted separate (freshFiber foreignComponent parent) fibers absent) actualFiber)
        (trans (resolveViewInactiveInsert {name} {key} {world} {error} {value} ne ke deps inserted foreignComponent parent fibers absent) resolved)
        (trans (resolveCommittedValuesInactiveInsert {name} {key} {world} {error} {value} ne ke deps view inserted foreignComponent parent fibers absent) actualCaps))
      (\other, foreign => lookupReplaceOther @{ne} other actor foreign payload fresh)
      where
        0 old : Registry name key value world error
        old = fibers
        0 fresh : Registry name key value world error
        fresh = insertBinding @{ne} inserted (freshFiber foreignComponent parent) fibers absent
        0 deps : List key
        deps = dependencies (componentDependencies (fiberComponent fiber))
        0 payload : Fiber name key value world error
        payload = finishPayloadAfterEffect ke fiber priorUndo view after undo
        0 leg : (table : Registry name key value world error) ->
          (0 wf : registryWellFormed @{ne} @{ke} (the (SystemState name key value world error) (MkSystemState ambient table)) = True) ->
          (0 found : lookupFiber {name} {key} {value} {world} {error} @{ne} actor table = Just fiber) ->
          (0 returnsView : resolveView @{ne} @{ke} {value} {world} {error} deps table = Just view) ->
          (0 returnsCaps : resolveCommittedValues @{ne} @{ke} {value} {world} {error} deps view table = Just caps) ->
          NativeActionShape name key world error value ne ke (LAdvance actor) (MkSystemState ambient table) LFinishTag
            (MkRuntimeSnapshot (localWorld after) (replaceEntries @{ne} actor payload (bindings table)))
        leg table wf found returnsView returnsCaps = MkNativeActionShape
          (MkSystemState (localWorld after) (replaceBinding @{ne} actor payload table))
          (checkedFromRaw ne ke (LAdvance actor) (MkSystemState ambient table)
            (MkSystemState (localWorld after) (replaceBinding @{ne} actor payload table)) LFinishTag wf
            (singletonFinishRaw ne ke actor (MkSystemState ambient table) fiber step priorUndo view caps after undo found continuation returnsCaps ran
              (rewrite live in rewrite returnsView in trans (viewEqSameNameList ne view view)
                (sameNameListReflexive ne (DGamma.Calculus.viewProviders view)))))
          (nativeReplaceSnapshot ne actor payload (localWorld after) table)
