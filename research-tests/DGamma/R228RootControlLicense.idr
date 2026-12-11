module DGamma.R228RootControlLicense

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionCommuteCore
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Retirement changes existing control, not the declared provision scan.
public export
0 retireRootGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (request : CoeffectSpec key) ->
  (actor : name) -> (old : Fiber name key value world error) ->
  (source : Registry name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor source = Just old ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} request
    (bindings (replaceBinding @{nameEq} {value = FiberAt name key value world error} actor (retireFiber old) source)) =
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} request (bindings source)
retireRootGuard {name} {key} {world} {error} {value} nameEq keyEq request actor old
  (MkCoeffectContext entries unique) found =
    provisionsDisjointRetireEntries {name} {key} {world} {error} {value} nameEq keyEq request entries actor old found

||| Removing the actual row cannot create an overlapping provider.
public export
0 removeRootGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (request : CoeffectSpec key) ->
  (actor : name) -> (source : Registry name key value world error) ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} request (bindings source) = True ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} request
    (bindings (deleteBinding @{nameEq} {value = FiberAt name key value world error} actor source)) = True
removeRootGuard {name} {key} {world} {error} {value} nameEq keyEq request actor source guarded =
  replace {p = \entries => provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} request entries = True}
    (sym (deleteBindingRuntimeBindings nameEq actor source))
    (provisionsDisjointDelete {name} {key} {world} {error} {value} nameEq keyEq request (bindings source) actor guarded)
