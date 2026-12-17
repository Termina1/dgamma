module DGamma.CP5L3R47ProviderOfInstalled

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import DGamma.CP5L3R46MemberAtLookup
import DGamma.CP5L3R47InstalledDeclares
import DGamma.CP5L3R47InstalledScanHit
import DGamma.CP5L3R47SelectedInstalled
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Pairwise disjoint declared provisions identify the actual scan result
||| with any Active row that has this key installed. No row order is needed.
public export
0 l3r47ProviderOfInstalled :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (wanted : key) ->
  (fibers : Registry name key value world error) ->
  pairwiseProvisionInvariant @{keyEq} {value = value} {world = world} {error = error}
    (registryFibers {value = value} {world = world} {error = error} fibers) = True ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor fibers = Just cell -> isActive (fiberLifecycle cell) = True ->
  memberKey @{keyEq} wanted (ownedValues (fiberTable cell)) = True ->
  providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted fibers = Just actor
l3r47ProviderOfInstalled {name} {key} {value} {world} {error} nameEq keyEq wanted fibers pairwise actor cell found active installed =
  case isJustTrueWitness (providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted fibers)
    (l3r47InstalledScanHit nameEq keyEq wanted (registryFibers fibers) actor cell
      (l3r46MemberAtLookup nameEq fibers actor cell found) active installed) of
    (selected ** scanned) => identify selected scanned
      (providerOfSound nameEq keyEq wanted selected fibers scanned)
  where
    0 identify : (selected : name) ->
      providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted fibers = Just selected ->
      ProviderOfSound name key world error value nameEq keyEq wanted selected fibers ->
      providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted fibers = Just actor
    identify selected scanned sound = replace
      {p = \n : name => providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted fibers = Just n}
      (pairwiseSharedProvisionSameName keyEq (registryFibers fibers) pairwise
        selected actor (providerOfFiber sound) cell
        (l3r46MemberAtLookup nameEq fibers selected (providerOfFiber sound) (providerOfLookup sound))
        (l3r46MemberAtLookup nameEq fibers actor cell found) wanted
        (l3r47InstalledDeclares keyEq wanted (providerOfFiber sound) (l3r47SelectedInstalled sound))
        (l3r47InstalledDeclares keyEq wanted cell installed)) scanned
