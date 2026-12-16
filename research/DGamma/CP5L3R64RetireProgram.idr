module DGamma.CP5L3R64RetireProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48CheckedRetireLookup
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R64ProgramRow
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Retirement changes only the flag at the actual checked owner row.
public export
0 l3r64RetireProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (ORetire actor) before = Just (tag, afterState)) ->
  {selected : List (L3R61Forward whole)} ->
  l3r64ProgramRow nameEq keyEq actor selected (lookupFiber @{nameEq} actor (registry before)) ->
  l3r64ProgramRow nameEq keyEq actor selected (lookupFiber @{nameEq} actor (registry afterState))
l3r64RetireProgram {name} {key} {world} {error} {value} nameEq keyEq actor {whole} before afterState tag checked {selected} prior =
  observe (lookupFiber @{nameEq} actor (registry before)) Refl
  where
    0 forgetBit : (fiber : Fiber name key value world error) ->
      l3r64ProgramRow nameEq keyEq actor selected (Just fiber) ->
      l3r64ProgramRow nameEq keyEq actor selected (Just (retireFiber fiber))
    forgetBit (MkFiber _ _ _ _ (Inactive _)) word = word
    forgetBit (MkFiber _ _ _ _ (Reloading _ _ _)) word = word
    forgetBit (MkFiber _ _ _ _ (Active _ _)) word = word
    forgetBit (MkFiber _ _ _ _ (Unloading _ _ _)) word = word

    0 observedAbsent : (state : SystemState name key value world error) ->
      lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry state) = Nothing ->
      applyAction {name} {key} {world} {error} {value} @{nameEq} @{keyEq} (ORetire actor) state = Nothing
    observedAbsent (MkSystemState _ _) absent = rewrite absent in Refl

    0 observe : (row : Maybe (Fiber name key value world error)) ->
      (0 found : lookupFiber @{nameEq} actor (registry before) = row) ->
      l3r64ProgramRow nameEq keyEq actor selected (lookupFiber @{nameEq} actor (registry afterState))
    observe Nothing found = void (nothingIsNotJust (trans (sym (observedAbsent before found))
      (checkedActionProjects nameEq keyEq (ORetire actor) before afterState tag checked)))
    observe (Just fiber) found = replace {p = l3r64ProgramRow nameEq keyEq actor selected}
      (sym (l3r48CheckedRetireLookup nameEq keyEq actor before afterState tag fiber found checked))
      (forgetBit fiber (replace {p = l3r64ProgramRow nameEq keyEq actor selected} found prior))
