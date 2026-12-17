module DGamma.CP5L3R42InsertRootFields

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionRetainedAction
import DGamma.CP5L3R42RootCellFields
import DGamma.CP5L3R42RootProjection
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A successful own Insert begins from absence. A root starts unretired;
||| an own generated Insert still contributes no root projection.
public export
0 l3r42InsertRootFields :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (parent : Parent name) -> (component : Component key value world error) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} (OInsert actor parent component) before = Just (tag, afterState) ->
  (l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry before)) = Nothing,
   l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry afterState)) =
     l3r42RootCellFields parent component False)
l3r42InsertRootFields nameEq keyEq actor parent component before afterState tag raw =
  (cong l3r42RootProjection (successfulInsertAbsent nameEq keyEq actor parent component before afterState tag raw),
   cong l3r42RootProjection (oInsertResultLookup nameEq keyEq actor parent component before afterState tag raw))
