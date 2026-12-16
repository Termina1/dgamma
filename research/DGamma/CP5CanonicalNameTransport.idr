module DGamma.CP5CanonicalNameTransport

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total

export
0 nameImageInjective : (move : NameBijection name) ->
  {a, b : name} -> renameForward move a = renameForward move b -> a = b
nameImageInjective move {a} {b} same = trans (sym (renameLeftInverse move a))
  (trans (cong (renameBackward move) same) (renameLeftInverse move b))

public export
transportParent : NameBijection name -> Parent name -> Parent name
transportParent move Root = Root
transportParent move (ChildOf p) = ChildOf (renameForward move p)

public export
transportView : NameBijection name -> View name deps -> View name deps
transportView move EmptyView = EmptyView
transportView move (ProviderView p tail) = ProviderView (renameForward move p) (transportView move tail)

public export
transportLife : NameBijection name -> Lifecycle key value world error name deps provision ->
  Lifecycle key value world error name deps provision
transportLife move (Inactive outcome) = Inactive outcome
transportLife move (Reloading rest undo view) = Reloading rest undo (transportView move view)
transportLife move (Active undo view) = Active undo (transportView move view)
transportLife move (Unloading undo view outcome) = Unloading undo (transportView move view) outcome

public export
transportFiber : NameBijection name -> Fiber name key value world error -> Fiber name key value world error
transportFiber move (MkFiber component parent bit table life) =
  MkFiber component (transportParent move parent) bit table (transportLife move life)

public export
transportEntry : {name, key, world, error : Type} -> {value : key -> Type} ->
  NameBijection name -> Binding name (FiberAt name key value world error) -> Binding name (FiberAt name key value world error)
transportEntry move (Bind owner fiber) = Bind (renameForward move owner) (transportFiber move fiber)

private
0 imageMember : {name, key, world, error : Type} -> {value : key -> Type} ->
  (move : NameBijection name) -> (owner : name) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  Elem (renameForward move owner) (bindingKeys (map (transportEntry {name} {key} {world} {error} {value} move) entries)) -> Elem owner (bindingKeys entries)
imageMember move owner [] member impossible
imageMember {name} {key} {world} {error} {value} move owner (Bind current fiber :: rest) member = descend _ member Refl
  where
    0 descend : (observed : name) ->
      Elem observed (renameForward move current :: bindingKeys (map (transportEntry {name} {key} {world} {error} {value} move) rest)) ->
      renameForward move owner = observed -> Elem owner (current :: bindingKeys rest)
    descend _ Here same = replace {p = \n => Elem n (current :: bindingKeys rest)} (sym (nameImageInjective move same)) Here
    descend _ (There later) Refl = There (imageMember move owner rest later)

private
0 imageUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  (move : NameBijection name) -> (entries : List (Binding name (FiberAt name key value world error))) ->
  UniqueKeys (bindingKeys entries) -> UniqueKeys (bindingKeys (map (transportEntry {name} {key} {world} {error} {value} move) entries))
imageUnique move [] UniqueNil = UniqueNil
imageUnique move (Bind owner fiber :: rest) (UniqueCons missing distinct) =
  UniqueCons (missing . imageMember move owner rest) (imageUnique move rest distinct)

public export
transportRegistry : {name, key, world, error : Type} -> {value : key -> Type} ->
  NameBijection name -> Registry name key value world error -> Registry name key value world error
transportRegistry {name} {key} {world} {error} {value} move (MkCoeffectContext entries distinct) = MkCoeffectContext
  (map (transportEntry {name} {key} {world} {error} {value} move) entries) (imageUnique move entries distinct)

public export
transportState : {name, key, world, error : Type} -> {value : key -> Type} ->
  NameBijection name -> SystemState name key value world error -> SystemState name key value world error
transportState move (MkSystemState ambient entries) = MkSystemState ambient (transportRegistry move entries)

export
0 imageLookupEntries : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (move : NameBijection name) -> (owner : name) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  lookupEntries @{ne} (renameForward move owner) (map (transportEntry {name} {key} {world} {error} {value} move) entries) =
  map (transportFiber move) (lookupEntries @{ne} owner entries)
imageLookupEntries ne move owner [] = Refl
imageLookupEntries ne move owner (Bind current fiber :: rest) with (decEq @{ne} owner current)
  imageLookupEntries ne move owner (Bind owner fiber :: rest) | Yes Refl with (decEq @{ne} (renameForward move owner) (renameForward move owner))
    imageLookupEntries ne move owner (Bind owner fiber :: rest) | Yes Refl | Yes Refl = Refl
    imageLookupEntries ne move owner (Bind owner fiber :: rest) | Yes Refl | No different = void (different Refl)
  imageLookupEntries ne move owner (Bind current fiber :: rest) | No different with (decEq @{ne} (renameForward move owner) (renameForward move current))
    imageLookupEntries ne move owner (Bind current fiber :: rest) | No different | Yes same = void (different (nameImageInjective move same))
    imageLookupEntries ne move owner (Bind current fiber :: rest) | No different | No _ = imageLookupEntries ne move owner rest

export
0 imageLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (move : NameBijection name) -> (owner : name) ->
  (fibers : Registry name key value world error) ->
  lookupFiber {key} {value} {world} {error} @{ne} (renameForward move owner) (transportRegistry {name} {key} {world} {error} {value} move fibers) =
  map (transportFiber move) (lookupFiber {key} {value} {world} {error} @{ne} owner fibers)
imageLookup {name} {key} {world} {error} {value} ne move owner (MkCoeffectContext entries _) = imageLookupEntries {name} {key} {world} {error} {value} ne move owner entries
