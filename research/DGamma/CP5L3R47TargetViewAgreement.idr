module DGamma.CP5L3R47TargetViewAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R47RenameView
import DGamma.CP5L3R47ResolveViewAgreement
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift actual scans to the two target computations after the literal
||| component and retirement bit have been identified. Tables can differ.
public export
0 l3r47TargetViewAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (raw : NameBijection name) ->
  (left, right : Registry name key value world error) ->
  ((wanted : key) -> map (renameForward raw)
    (providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted left) =
    providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted right) ->
  (component : Component key value world error) -> (parentL, parentR : Parent name) ->
  (retiring : Bool) ->
  (tableL, tableR : OwnedTable key value (componentProvisions component)) ->
  (lifeL, lifeR : Lifecycle key value world error name (dependencies (componentDependencies component))
    (componentProvisions component)) ->
  map (l3r47RenameView raw)
    (targetFiber @{nameEq} @{keyEq} (MkFiber component parentL retiring tableL lifeL) left) =
  targetFiber @{nameEq} @{keyEq} (MkFiber component parentR retiring tableR lifeR) right
l3r47TargetViewAgreement nameEq keyEq raw left right providers component parentL parentR True tableL tableR lifeL lifeR =
  trans (cong (map (l3r47RenameView raw)) (targetFiberExplicit nameEq keyEq component parentL True tableL lifeL left))
    (sym (targetFiberExplicit nameEq keyEq component parentR True tableR lifeR right))
l3r47TargetViewAgreement nameEq keyEq raw left right providers component parentL parentR False tableL tableR lifeL lifeR =
  trans (cong (map (l3r47RenameView raw)) (targetFiberExplicit nameEq keyEq component parentL False tableL lifeL left))
    (trans (l3r47ResolveViewAgreement nameEq keyEq raw left right providers (dependencies (componentDependencies component)))
      (sym (targetFiberExplicit nameEq keyEq component parentR False tableR lifeR right)))
