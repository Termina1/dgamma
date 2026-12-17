module DGamma.CP5L3R53OwnTableFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.CP5L3R48CheckedRetireLookup
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a physical spine frame with its actual aligned action: a foreign
||| update or an own Retire. The readback preserves only this own table.
public export
0 l3r53OwnTableFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {before, afterState : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState) ->
  Either (Not (actor = actionOwner action)) (action = ORetire actor) ->
  (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry before) = Just cell ->
  (next : Fiber name key value world error **
    ( lookupFiber @{nameEq} actor (registry afterState) = Just next,
      ownedValues (fiberTable cell) = ownedValues (fiberTable next) ))
l3r53OwnTableFrame nameEq keyEq actor {before} {afterState} action tag checked (Left different) cell found =
  (cell ** (trans (l3r48CheckedForeignLookup nameEq keyEq actor before afterState action tag checked different) found, Refl))
l3r53OwnTableFrame nameEq keyEq actor {before} {afterState} action tag checked (Right ownRetire)
    (MkFiber component parent bit table life) found = case ownRetire of
  Refl => (MkFiber component parent True table life **
    (l3r48CheckedRetireLookup nameEq keyEq actor before afterState tag (MkFiber component parent bit table life) found checked, Refl))
