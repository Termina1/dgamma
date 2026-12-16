module DGamma.CP5L3R42RemoveRootFields

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4ParentSafety
import DGamma.CP5L3R42RootProjection
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native Remove clears the projection completely, not just its retired bit.
public export
0 l3r42RemoveRootFields :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} (ORemove actor) before = Just (tag, afterState) ->
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry afterState)) = Nothing
l3r42RemoveRootFields nameEq keyEq actor before afterState tag raw =
  cong l3r42RootProjection (removeTargetIsAbsent nameEq keyEq actor before afterState tag raw)
