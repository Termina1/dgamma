module DGamma.L2R59ReachedReleaseValidity

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R30ReleaseRoutes

%default total
%unbound_implicits off

||| Validate the actual reached cut of a checked release/root spine.
||| Preserve validity through its exact dependent states; no observation
||| about a separately constructed destination is needed.
export
0 reachedReleaseValid : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {ambient : world} -> {source : Registry name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} ->
  {final : SystemState name key value world error} ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots final) ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState {name} {key} {world} {error} {value} ambient source) = True) ->
  registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} final = True
reachedReleaseValid {name} {key} {world} {error} {value} ne ke (ReleasesDone births) valid = atRoots births valid
  where
    0 atRoots : {first, end : SystemState name key value world error} ->
      {items : List (name, Component key value world error)} ->
      RootRoute {name} {key} {world} {error} {value} ne ke items first end ->
      (0 before : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} first = True) -> registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} end = True
    atRoots RootsDone before = before
    atRoots {first} (RootStep {middle} actor component checked tail) before =
      atRoots tail (checkedActionTargetValid ne ke (OInsert actor Root component) first middle OInsertTag checked)
reachedReleaseValid {name} {key} {world} {error} {value} ne ke {ambient} {source} (ReleaseStep child checked tail) valid =
  reachedReleaseValid ne ke tail (checkedActionTargetValid ne ke (ORemove child)
    (MkSystemState {name} {key} {world} {error} {value} ambient source) (MkSystemState {name} {key} {world} {error} {value} ambient (deleteBinding {key = name} {value = FiberAt name key value world error} @{ne} child source)) ORemoveTag checked)
