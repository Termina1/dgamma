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
