module DGamma.L2R29ChildRemovals

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionPlanSuccess
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4RuntimeBindings
import DGamma.L2R5Extensional
import DGamma.L2R10PhaseScan
import DGamma.L2R29ChildSquare
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Successful raw removal from the exact observed binding and all three
||| operational guards of ORemove. Reliance is a separate LUnload check;
||| this lemma never infers it from the absence of child pointers.
export
0 removeAtPresent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (ambient : world) ->
  (source : Registry name key value world error) -> (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} actor source = Just fiber) ->
  (0 allowed : retired fiber && isInactive (fiberLifecycle fiber) && not (hasChild {name} {key} {world} {error} {value} @{ne} actor source) = True) ->
  applyAction {name} {key} {world} {error} {value} @{ne} @{ke} (ORemove actor) (MkSystemState ambient source) =
    Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} actor source))
removeAtPresent ne ke actor ambient source fiber found allowed = rewrite found in rewrite allowed in Refl

||| Change only the childlessness conjunct from one checked deletion cut
||| to another. The precise retired/inactive fiber has not changed.
export
0 removalGuardWithChildlessness : {name, key, world, error : Type} -> {value : key -> Type} ->
  (fiber : Fiber name key value world error) -> (old, next : Bool) ->
  (0 oldEmpty : old = False) -> (0 nextEmpty : next = False) ->
  (0 allowed : retired fiber && isInactive (fiberLifecycle fiber) && not old = True) ->
  retired fiber && isInactive (fiberLifecycle fiber) && not next = True
removalGuardWithChildlessness fiber old next oldEmpty nextEmpty allowed =
  replace {p = \bit => retired fiber && isInactive (fiberLifecycle fiber) && not bit = True}
    (trans oldEmpty (sym nextEmpty)) allowed
