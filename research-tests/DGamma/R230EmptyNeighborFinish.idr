module DGamma.R230EmptyNeighborFinish

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4ProgressPotential
import DGamma.CP4ProgressReliance
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP4DeletionSelectedForeignLifecycleCore
import DGamma.CP5O19ActivationResolutionSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R227AttachedRootFrame
import DGamma.R228RootRemoveAlgebra
import DGamma.R230SerialRootBegin
import DGamma.R230TypedFreshBegin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Both Inactive and Reloading are absent as providers. Replacing the
||| actual present owner preserves the full target resolver of every reader.
public export
0 reloadKeepsResolver :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) ->
  (actor : name) -> (reader : Component key value world error) -> (parent : Parent name) ->
  (table : OwnedTable key value (componentProvisions reader)) ->
  (view : View name (dependencies (componentDependencies reader))) ->
  (source : Registry name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor source =
    Just (MkFiber reader parent False table (Inactive Nothing)) ->
  resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps
    (replaceBinding @{nameEq} actor
      (MkFiber reader parent False table (Reloading (componentProgram reader) id view)) source) =
  resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps source
reloadKeepsResolver nameEq keyEq [] actor reader parent table view source found = Refl
reloadKeepsResolver {name} {key} {world} {error} {value} nameEq keyEq (k :: ks) actor reader parent table view
  (MkCoeffectContext entries unique) found =
    o19ResolveHeadObserved nameEq keyEq k ks
      (replaceBinding @{nameEq} actor
        (MkFiber reader parent False table (Reloading (componentProgram reader) id view)) (MkCoeffectContext entries unique))
      (MkCoeffectContext entries unique)
      (providerOf {name} {key} {value} {world} {error} @{nameEq} @{keyEq} k (MkCoeffectContext entries unique))
      (o19ProviderReplaceEntries nameEq keyEq k actor
        (MkFiber reader parent False table (Reloading (componentProgram reader) id view)) entries Refl
        (\other, member => rewrite justInjective (trans (sym (lookupEntryFromElem nameEq entries unique member)) found) in Refl))
      Refl (reloadKeepsResolver nameEq keyEq ks actor reader parent table view (MkCoeffectContext entries unique) found)

||| The actual local update leaves its exact new row installed.
public export
0 emptyNeighborReplacementFound :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (actor : name) ->
  (old, next : Fiber name key value world error) -> (source : Registry name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor source = Just old ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (replaceBinding @{nameEq} actor next source) = Just next
emptyNeighborReplacementFound nameEq actor old next (MkCoeffectContext entries unique) found =
  lookupReplaceEntries @{nameEq} actor old next entries found

||| Exact empty-program LFinish branch. A resolved target is necessary:
||| a stale target would take Divert even on the empty program.
public export
0 finishEmptyRawFromSnapshot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (ambient : world) -> (opened : Registry name key value world error) ->
  (reader : Component key value world error) -> (parent : Parent name) ->
  (table : OwnedTable key value (componentProvisions reader)) ->
  (view : View name (dependencies (componentDependencies reader))) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor opened =
    Just (MkFiber reader parent False table (Reloading [] id view)) ->
  resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (dependencies (componentDependencies reader)) opened = Just view ->
  applyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient opened) =
    Just (LFinishTag, MkSystemState ambient (replaceBinding @{nameEq} actor
      (MkFiber reader parent False table (Active id view)) opened))
finishEmptyRawFromSnapshot nameEq keyEq actor ambient opened reader parent table view found resolved =
  rewrite found in rewrite resolved in
    rewrite trans (viewEqSameNameList nameEq view view) (sameNameListReflexive nameEq (DGamma.Calculus.viewProviders view)) in Refl
