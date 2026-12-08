module DGamma.L2R29RootSuffix

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R5Extensional
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| The suffix is an actual native path, restricted here to root births.
||| Every element is checked at its original state and uses the named Eq.
public export
data RootBirthSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> {initial, final : SystemState name key value world error} ->
  Transitions initial final -> Type where
  RootSuffixEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {state : SystemState name key value world error} ->
    RootBirthSuffix ne ke (the (Transitions state state) NoTransitions)
  RootSuffixMore : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {initial, middle, final : SystemState name key value world error} ->
    (root : name) -> (component : Component key value world error) -> (tag : RuleTag) ->
    (0 checked : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (OInsert root Root component) initial = Just (tag, middle)) ->
    (rest : Transitions middle final) -> RootBirthSuffix ne ke rest ->
    RootBirthSuffix ne ke (MoreTransitions (Fired {before = initial} {afterState = middle} ne ke (OInsert root Root component) tag checked) rest)
