module DGamma.R274DistinctRootChildKey

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen

%default total
%unbound_implicits off

||| Pairwise provision disjointness compares present rows, including a
||| fresh inactive Root. No claim concerns availability at other cuts.
public export
0 r274DistinctRootChildKey : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (state : SystemState name key value world error) ->
  registryWellFormed @{nameEq} @{keyEq} state = True -> (root, child, owner : name) ->
  (payload : Component key value world error) -> (row : Fiber name key value world error) ->
  lookupFiber @{nameEq} root (registry state) = Just (freshFiber payload Root) ->
  lookupFiber @{nameEq} child (registry state) = Just row -> fiberParent row = ChildOf owner ->
  (wanted : key) -> Elem wanted (dependencies (componentProvisions payload)) ->
  Elem wanted (dependencies (componentProvisions (fiberComponent row))) -> Void
r274DistinctRootChildKey nameEq keyEq state valid root child owner payload row present found childOf wanted rootKey childKey =
  different (pairwiseSharedProvisionSameName keyEq (registryFibers (registry state))
    (registryWellFormedPairwiseOpenAnchor nameEq keyEq state valid) root child (freshFiber payload Root) row
    (lookupEntryElemOpenAnchor nameEq root (registryFibers (registry state)) (freshFiber payload Root)
      (lookupFiberEntries nameEq root (freshFiber payload Root) (registry state) present))
    (lookupEntryElemOpenAnchor nameEq child (registryFibers (registry state)) row
      (lookupFiberEntries nameEq child row (registry state) found)) wanted rootKey childKey)
  where
    0 different : Not (root = child)
    different same = incompatible (trans (cong fiberParent (justInjective (trans
      (sym (replace {p = \n => lookupFiber @{nameEq} n (registry state) = Just (freshFiber payload Root)} same present)) found))) childOf)
      where
        0 incompatible : Root {name} = ChildOf owner -> Void
        incompatible Refl impossible
