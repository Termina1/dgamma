module DGamma.R230SerialRootBegin

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionSelectedForeignLifecycleBegin
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R227AttachedFirstSource
import DGamma.R227AttachedRootFrame
import DGamma.R228RootRemoveAlgebra
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Replay the evaluator's exact Begin shape from readback of its original
||| row and resolver. The resulting accumulator is the typed identity.
public export
0 beginRawFromSnapshot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  (reader : Component key value world error) -> (parent : Parent name) ->
  (table : OwnedTable key value (componentProvisions reader)) ->
  (snapshot : View name (dependencies (componentDependencies reader))) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor source =
    Just (MkFiber reader parent False table (Inactive Nothing)) ->
  resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (dependencies (componentDependencies reader)) source = Just snapshot ->
  applyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LBegin actor)
    (MkSystemState ambient source) = Just (LBeginTag,
      MkSystemState ambient (replaceBinding @{nameEq} actor
        (MkFiber reader parent False table (Reloading (componentProgram reader) id snapshot)) source))
beginRawFromSnapshot nameEq keyEq actor ambient source reader parent table snapshot owner resolved =
  rewrite owner in rewrite resolved in Refl
