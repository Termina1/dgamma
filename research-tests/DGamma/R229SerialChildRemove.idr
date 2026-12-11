module DGamma.R229SerialChildRemove

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R227AttachedFirstSource
import DGamma.R228RootControlCut
import DGamma.R228RootRemoveAlgebra
import DGamma.R228RootRemoveSquare
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A root adds no child for any owner; native child-presence can be read
||| equally on the exact insertion target or the old registry.
public export
0 serialRootChildScan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (root, removed : name) ->
  (component : Component key value world error) ->
  (source : Registry name key value world error) ->
  (absent : lookupFiber @{nameEq} root source = Nothing) ->
  hasChild {name} {key} {value} {world} {error} @{nameEq} removed
    (insertBinding @{nameEq} root (freshFiber component Root) source absent) =
  hasChild {name} {key} {value} {world} {error} @{nameEq} removed source
serialRootChildScan {name} {key} {world} {error} {value} nameEq root removed component source absent =
  cong (hasChildIn {name} {key} {value} {world} {error} @{nameEq} removed)
    (insertBindingRuntimeBindings nameEq root (freshFiber component Root) source absent)

||| The row about to be removed really has a parent. It therefore is not
||| the newly inserted root, even before an old lookup has been recovered.
public export
0 serialRemovedNotRoot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (root, removed, parent : name) ->
  (component : Component key value world error) ->
  (source : Registry name key value world error) ->
  (absent : lookupFiber @{nameEq} root source = Nothing) ->
  (old : Fiber name key value world error) ->
  lookupFiber @{nameEq} removed (insertBinding @{nameEq} root (freshFiber component Root) source absent) = Just old ->
  fiberParent old = ChildOf parent -> Not (removed = root)
serialRemovedNotRoot {name} {key} {world} {error} {value} nameEq root removed parent component source absent old found attached same =
  case trans (sym attached) (cong fiberParent (justInjective
    (trans (sym (replace {p = \named => lookupFiber {name} {key} {value} {world} {error} @{nameEq} named
      (insertBinding @{nameEq} root (freshFiber component Root) source absent) = Just old} same found))
      (lookupInserted @{nameEq} root (freshFiber component Root) source absent)))) of Refl impossible

||| Recover the same child and its entire removal guard at the earlier cut.
||| The late leaf observation is reflected, not assumed at the earlier cut.
public export
0 serialChildRemovalGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (root, removed, parent : name) ->
  (component : Component key value world error) ->
  (source : Registry name key value world error) ->
  (absent : lookupFiber @{nameEq} root source = Nothing) ->
  (old : Fiber name key value world error) ->
  (lateFound : lookupFiber @{nameEq} removed (insertBinding @{nameEq} root (freshFiber component Root) source absent) = Just old) ->
  (attached : fiberParent old = ChildOf parent) ->
  (retired old && isInactive (fiberLifecycle old) &&
    not (hasChild {name} {key} {value} {world} {error} @{nameEq} removed
      (insertBinding @{nameEq} root (freshFiber component Root) source absent))) = True ->
  hasChild {name} {key} {value} {world} {error} @{nameEq} removed
    (insertBinding @{nameEq} root (freshFiber component Root) source absent) = False ->
  (lookupFiber @{nameEq} removed source = Just old,
   (retired old && isInactive (fiberLifecycle old) &&
     not (hasChild {name} {key} {value} {world} {error} @{nameEq} removed source)) = True,
   hasChild {name} {key} {value} {world} {error} @{nameEq} removed source = False)
serialChildRemovalGuard {name} {key} {world} {error} {value} nameEq root removed parent component source absent old lateFound attached lateGuard lateLeaf =
  (trans (sym (lookupInsertOther @{nameEq} removed root
    (serialRemovedNotRoot nameEq root removed parent component source absent old lateFound attached)
    (freshFiber component Root) source absent)) lateFound,
   replace {p = \children => (retired old && isInactive (fiberLifecycle old) && not children) = True}
     (serialRootChildScan nameEq root removed component source absent) lateGuard,
   trans (sym (serialRootChildScan nameEq root removed component source absent)) lateLeaf)
