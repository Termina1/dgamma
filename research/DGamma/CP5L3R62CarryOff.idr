module DGamma.CP5L3R62CarryOff

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62ProgramInstalled
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Carry a selected-empty inventory across an actual uninstalled owner
||| edit. An installed packet cannot agree with the source observation.
public export
0 l3r62CarryOff :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {physical : Transitions first before} -> {selected : List (L3R61Forward whole)} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (0 source : installedAt @{nameEq} actor before = False) -> (0 destination : installedAt @{nameEq} actor afterState = False) ->
  L3R62ActorAt nameEq keyEq actor whole physical selected ->
  L3R62ActorAt nameEq keyEq actor whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions)) selected
l3r62CarryOff nameEq keyEq actor {whole} _ _ _ _ destination (L3R62Off _ _ _ _ _ _) =
  L3R62Off nameEq keyEq actor whole _ destination
l3r62CarryOff nameEq keyEq actor {before} _ _ _ source _
    (L3R62On _ _ _ _ _ {component} {parent} {bit} {table} {life} found program _ _) =
  absurd (trans (sym source) (trans (installedAtFound nameEq actor before (MkFiber component parent bit table life) found)
    (l3r62ProgramInstalled program)))
