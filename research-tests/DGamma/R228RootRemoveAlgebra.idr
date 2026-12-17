module DGamma.R228RootRemoveAlgebra

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionChildlessInvariant
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.R228RootControlLicense
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Inserting an actual fresh root neither changes the selected child nor adds
||| a child of it. The original verified removal guard licenses the new cut.
public export
0 removeGuardUnderFreshRoot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (root, removed : name) ->
  (component : Component key value world error) ->
  (source : Registry name key value world error) ->
  (absent : lookupFiber {name} {key} {value} {world} {error} @{nameEq} root source = Nothing) ->
  (old : Fiber name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} removed source = Just old ->
  (retired old && isInactive (fiberLifecycle old) &&
    not (hasChild {name} {key} {value} {world} {error} @{nameEq} removed source)) = True ->
  hasChild {name} {key} {value} {world} {error} @{nameEq} removed source = False ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} removed
      (insertBinding @{nameEq} root (freshFiber component Root) source absent) = Just old,
   (retired old && isInactive (fiberLifecycle old) &&
    not (hasChild {name} {key} {value} {world} {error} @{nameEq} removed
      (insertBinding @{nameEq} root (freshFiber component Root) source absent))) = True)
removeGuardUnderFreshRoot {name} {key} {world} {error} {value} nameEq root removed component source absent old found guarded leaf =
  (trans (lookupInsertOther @{nameEq} removed root
    (presentAbsentDistinct @{nameEq} removed root source old found absent)
    (freshFiber component Root) source absent) found,
   replace {p = \children => (retired old && isInactive (fiberLifecycle old) && not children) = True}
      (trans leaf (sym (hasChildInsertFalse {name} {key} {value} {world} {error} nameEq removed root component Root source absent
        (\same => case same of Refl impossible) leaf))) guarded)

||| Seal an explicitly derived raw endpoint with preservation, rather than
||| branching on the outcome of the alternate checked evaluator.
public export
0 checkRawAtExactEndpoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (before, afterState : SystemState name key value world error) ->
  registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} before = True ->
  applyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} action before = Just (tag, afterState) ->
  checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} action before = Just (tag, afterState)
checkRawAtExactEndpoint nameEq keyEq action tag before afterState valid actual =
  rewrite actual in
  rewrite preservationTheoremProof nameEq keyEq action before afterState tag valid actual in Refl

||| Execute the exact selected-row removal, not a new successful-check premise.
public export
0 removeRawAtFound :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (removed : name) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  (old : Fiber name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} removed source = Just old ->
  (retired old && isInactive (fiberLifecycle old) &&
    not (hasChild {name} {key} {value} {world} {error} @{nameEq} removed source)) = True ->
  applyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (ORemove removed)
    (MkSystemState ambient source) = Just (ORemoveTag, MkSystemState ambient (deleteBinding @{nameEq} removed source))
removeRawAtFound nameEq keyEq removed ambient source old found guarded =
  rewrite found in rewrite guarded in Refl

||| Build the native insertion from transferred guards; expose its actual
||| ordered binding projection instead of equating two freshness proofs.
public export
0 rootRawAtAbsent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root : name) ->
  (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  (absent : lookupFiber {name} {key} {value} {world} {error} @{nameEq} root source = Nothing) ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} (componentProvisions component) (bindings source) = True ->
  (reached : Registry name key value world error **
    (applyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (OInsert root Root component)
       (MkSystemState ambient source) = Just (OInsertTag, MkSystemState ambient reached),
     bindings reached = Bind root (freshFiber component Root) :: bindings source))
rootRawAtAbsent nameEq keyEq root component ambient source absent guarded =
  consume (setFreshFromAbsent nameEq root (freshFiber component Root) source absent)
  where
    0 consume : (observed : CoeffectApplied source **
      setFresh @{nameEq} root (freshFiber component Root) source = Just observed) ->
      (reached : Registry name key value world error **
        (applyAction @{nameEq} @{keyEq} (OInsert root Root component)
           (MkSystemState ambient source) = Just (OInsertTag, MkSystemState ambient reached),
         bindings reached = Bind root (freshFiber component Root) :: bindings source))
    consume (observed ** created) = (coeffectAfter observed **
      (rewrite guarded in rewrite created in Refl,
       trans (cong bindings (setFreshAfter nameEq root (freshFiber component Root) source observed created))
         (insertBindingRuntimeBindings nameEq root (freshFiber component Root) source
           (setFreshAbsent nameEq root (freshFiber component Root) source observed created))))

||| Computed endpoint comparison on ordered operational bindings only. The
||| two intrinsic context uniqueness proofs need not coincide.
public export
0 freshRootRemoveBindings :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (root, removed : name) ->
  (component : Component key value world error) ->
  (source : Registry name key value world error) ->
  (firstAbsent : lookupFiber {name} {key} {value} {world} {error} @{nameEq} root source = Nothing) ->
  (laterAbsent : lookupFiber {name} {key} {value} {world} {error} @{nameEq} root (deleteBinding @{nameEq} removed source) = Nothing) ->
  Not (root = removed) ->
  bindings (deleteBinding @{nameEq} removed (insertBinding @{nameEq} root (freshFiber component Root) source firstAbsent)) =
  bindings (insertBinding @{nameEq} root (freshFiber component Root) (deleteBinding @{nameEq} removed source) laterAbsent)
freshRootRemoveBindings nameEq root removed component source firstAbsent laterAbsent distinct =
  trans (deleteBindingAfterDistinctInsertBindings nameEq root removed distinct (freshFiber component Root) source firstAbsent)
    (sym (insertBindingRuntimeBindings nameEq root (freshFiber component Root) (deleteBinding @{nameEq} removed source) laterAbsent))
