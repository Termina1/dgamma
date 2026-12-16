module DGamma.CP5L3R47InstalledScanHit

import DGamma.Calculus
import DGamma.Coeffects
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| An installed key at an Active row makes the actual scan succeed.
||| An earlier hit may win; the name is recovered separately by disjointness.
public export
0 l3r47InstalledScanHit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (wanted : key) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  Elem (Bind actor cell) entries -> isActive (fiberLifecycle cell) = True ->
  memberKey @{keyEq} wanted (ownedValues (fiberTable cell)) = True ->
  isJust (providerIn @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted entries) = True
l3r47InstalledScanHit nameEq keyEq wanted (Bind _ _ :: _) actor cell Here active installed =
  rewrite active in rewrite installed in Refl
l3r47InstalledScanHit {name} {value} {world} {error} nameEq keyEq wanted (Bind current observed :: rest)
    actor cell (There later) active installed =
  consume (isActive (fiberLifecycle observed) && memberKey @{keyEq} wanted (ownedValues (fiberTable observed))) Refl
  where
    0 consume : (hit : Bool) ->
      (isActive (fiberLifecycle observed) && memberKey @{keyEq} wanted (ownedValues (fiberTable observed))) = hit ->
      isJust (providerIn @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        wanted (Bind current observed :: rest)) = True
    consume True headHit = rewrite headHit in Refl
    consume False headMiss = rewrite headMiss in
      l3r47InstalledScanHit nameEq keyEq wanted rest actor cell later active installed
