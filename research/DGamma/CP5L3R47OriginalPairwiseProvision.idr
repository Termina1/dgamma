module DGamma.CP5L3R47OriginalPairwiseProvision

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Preservation of validity along the actual aligned tape supplies the
||| endpoint's pairwise provision invariant, rather than assuming it.
public export
0 l3r47OriginalPairwiseProvision :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (tape : Transitions initial finalState) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  registryWellFormed @{nameEq} @{keyEq} {value = value} {world = world} {error = error} initial = True ->
  pairwiseProvisionInvariant @{keyEq} {value = value} {world = world} {error = error}
    (registryFibers {value = value} {world = world} {error = error} (registry finalState)) = True
l3r47OriginalPairwiseProvision nameEq keyEq tape aligned valid =
  registryWellFormedPairwiseOpenAnchor nameEq keyEq finalState
    (alignedTraceWellFormedEnd nameEq keyEq tape aligned valid)
