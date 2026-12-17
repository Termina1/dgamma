module DGamma.CP5L3R52QuietProviderSelection

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import DGamma.CP5L3R47InstalledDeclares
import DGamma.CP5L3R47ProviderOfInstalled
import DGamma.CP5L3R52QuietStableActive
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Identify the actual quiet scan from a stable, successful lookup.
||| Also expose the declared provider key for protocol precedence descent.
public export
0 l3r52QuietProviderSelection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) ->
  quiet @{nameEq} @{keyEq} state = True -> registryWellFormed @{nameEq} @{keyEq} state = True ->
  (provider : name) -> (wanted : key) -> {provided : value wanted} ->
  (snapshot : StableProviderValue name key world error value nameEq keyEq provider wanted provided state) ->
  ( providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry state) = Just provider,
    isActive (fiberLifecycle (stableValueFiber snapshot)) = True,
    Elem wanted (dependencies (componentProvisions (fiberComponent (stableValueFiber snapshot)))) )
l3r52QuietProviderSelection {name} {key} {world} {error} {value} nameEq keyEq state quietEnd valid provider wanted snapshot =
  assemble
    (l3r52QuietStableActive nameEq keyEq state quietEnd provider (stableValueFiber snapshot)
      (stableValueFound snapshot) (stableValueLifecycle snapshot))
    (cong isJust (trans (sym ownedLookup) (stableValuePresent snapshot)))
  where
    0 ownedLookup : providerValueAt @{nameEq} @{keyEq} provider wanted state =
      lookupBinding @{keyEq} wanted (ownedValues (fiberTable (stableValueFiber snapshot)))
    ownedLookup = rewrite stableValueFound snapshot in Refl
    0 assemble : isActive (fiberLifecycle (stableValueFiber snapshot)) = True ->
      memberKey @{keyEq} wanted (ownedValues (fiberTable (stableValueFiber snapshot))) = True ->
      ( providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry state) = Just provider,
        isActive (fiberLifecycle (stableValueFiber snapshot)) = True,
        Elem wanted (dependencies (componentProvisions (fiberComponent (stableValueFiber snapshot)))) )
    assemble active installed =
      ( l3r47ProviderOfInstalled nameEq keyEq wanted (registry state)
          (registryWellFormedPairwiseOpenAnchor nameEq keyEq state valid) provider (stableValueFiber snapshot)
          (stableValueFound snapshot) active installed,
        active, l3r47InstalledDeclares keyEq wanted (stableValueFiber snapshot) installed )
