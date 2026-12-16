module DGamma.CP5L3R64BeginProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OpeningSeed
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R64ProgramRow
import DGamma.CP5L3R64ProgramWord
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Begin seeds the full program at the actual new row. The same selected
||| word is empty because the observed source row really was inactive.
public export
0 l3r64BeginProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LBegin actor) before = Just (tag, afterState)) ->
  {selected : List (L3R61Forward whole)} ->
  l3r64ProgramRow nameEq keyEq actor selected (lookupFiber @{nameEq} actor (registry before)) ->
  l3r64ProgramRow nameEq keyEq actor selected (lookupFiber @{nameEq} actor (registry afterState))
l3r64BeginProgram nameEq keyEq actor before afterState tag checked {selected} prior =
  case lBeginBoundary nameEq keyEq actor before afterState tag checked of
    (rule, _, _) => case l3r48OpeningSeed nameEq keyEq actor before afterState
        (MkBeginStep (replace {p = \observed => checkedApplyAction @{nameEq} @{keyEq} (LBegin actor) before = Just (observed, afterState)} rule checked)) of
      (component ** _ ** _ ** _ ** (source, _, dest)) =>
        publish component (replace {p = l3r64ProgramRow nameEq keyEq actor selected} source prior) dest
  where
    0 publish : (component : Component key value world error) -> (0 empty : selected = []) ->
      {p : Parent name} -> {t : OwnedTable key value (componentProvisions component)} ->
      {v : View name (dependencies (componentDependencies component))} ->
      (0 dest : lookupFiber @{nameEq} actor (registry afterState) =
         Just (MkFiber component p False t (Reloading (componentProgram component) id v))) ->
      l3r64ProgramRow nameEq keyEq actor selected (lookupFiber @{nameEq} actor (registry afterState))
    publish component empty dest = replace
      {p = \word => l3r64ProgramRow nameEq keyEq actor word (lookupFiber @{nameEq} actor (registry afterState))}
      (sym empty) (replace {p = l3r64ProgramRow nameEq keyEq actor []} (sym dest)
        (L3R64WordEnd nameEq keyEq actor component))
