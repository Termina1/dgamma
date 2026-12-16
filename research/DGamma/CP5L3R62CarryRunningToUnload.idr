module DGamma.CP5L3R62CarryRunningToUnload

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62CarryInstalled
import DGamma.CP5L3R62ProgramAt
import DGamma.CP5L3R62ReadRunningBlock
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Shared consumer for no-push transitions out of Reloading. Separate
||| native readers prove the destination row and the real effect frame.
public export
0 l3r62CarryRunningToUnload :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {physical : Transitions first before} -> {selected : List (L3R61Forward whole)} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} -> {outcome : Maybe error} ->
  {remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (0 source : lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent bit table (Reloading remaining undo view))) ->
  (0 destination : lookupFiber @{nameEq} actor (registry afterState) = Just (MkFiber component parent bit table (Unloading undo view outcome))) ->
  (0 related : EffectStateRelated keyEq (projectEffectState @{nameEq} before) (projectEffectState @{nameEq} afterState)) ->
  L3R62ActorAt nameEq keyEq actor whole physical selected ->
  L3R62ActorAt nameEq keyEq actor whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions)) selected
l3r62CarryRunningToUnload nameEq keyEq actor {component} {selected} {remaining} action tag checked source destination related observed =
  case l3r62ReadRunningBlock source observed of
    (stamp ** consumed ** (program, count, _, block)) => l3r62CarryInstalled stamp block action tag checked destination
      (L3R62Unloading component selected consumed remaining program count) (L3R56Bridge related L3R56Stay)
