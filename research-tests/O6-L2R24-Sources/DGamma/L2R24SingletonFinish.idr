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
