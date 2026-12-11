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
