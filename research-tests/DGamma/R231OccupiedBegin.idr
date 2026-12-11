module DGamma.R231OccupiedBegin

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionSelectedForeignLifecycleBegin
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP4DeletionRelationalActionOrchestration
import DGamma.CP4ProgressProgramBound
import DGamma.R230SerialRootBegin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The inserted declaration occupies a key even before the fiber is active.
public export
0 insertedOverlapDisjointFalse :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root : name) ->
  (rootComponent : Component key value world error) -> (query : CoeffectSpec key) ->
  (source : Registry name key value world error) ->
  (0 absent : lookupFiber @{nameEq} root source = Nothing) ->
  provisionOverlap @{keyEq} query (componentProvisions rootComponent) = True ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} query
    (bindings (insertBinding @{nameEq} root (freshFiber rootComponent Root) source absent)) = False
insertedOverlapDisjointFalse {name} {key} {world} {error} {value}
  nameEq keyEq root rootComponent query source absent overlaps =
  rewrite insertBindingRuntimeBindings nameEq root (freshFiber rootComponent Root) source absent in
  rewrite overlaps in Refl
