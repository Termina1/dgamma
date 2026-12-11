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
