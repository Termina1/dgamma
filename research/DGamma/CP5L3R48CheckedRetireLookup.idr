module DGamma.CP5L3R48CheckedRetireLookup

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual selected retirement replaces just the retirement flag;
||| neither the program position nor the stored inverse changes.
public export
0 l3r48CheckedRetireLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry before) = Just cell ->
  checkedApplyAction @{nameEq} @{keyEq} (ORetire actor) before = Just (tag, afterState) ->
  lookupFiber @{nameEq} actor (registry afterState) = Just (retireFiber cell)
l3r48CheckedRetireLookup nameEq keyEq actor (MkSystemState ambient source) afterState tag cell found checked =
  readRaw (checkedActionProjects nameEq keyEq (ORetire actor) (MkSystemState ambient source) afterState tag checked)
  where
    0 readRaw : applyAction @{nameEq} @{keyEq} (ORetire actor) (MkSystemState ambient source) = Just (tag, afterState) ->
      lookupFiber @{nameEq} actor (registry afterState) = Just (retireFiber cell)
    readRaw raw = case justInjective (replace
      {p = \seen => seen = Just (tag, afterState)}
      (the (applyAction @{nameEq} @{keyEq} (ORetire actor) (MkSystemState ambient source) =
        Just (ORetireTag, MkSystemState ambient (replaceBinding @{nameEq} actor (retireFiber cell) source)))
        (rewrite found in Refl)) raw) of
      Refl => lookupReplacedFiber @{nameEq} actor cell (retireFiber cell) source found
