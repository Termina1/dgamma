module DGamma.R277RightCoreVeto

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow

%default total
%unbound_implicits off

||| Refusal concerns a particular native right-core edge. If it is a
||| control of the opposite actor, retain the actual checked ChildOf row.
public export
data R277RightCoreVeto :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) ->
  {before, afterState : SystemState name key value world error} -> Transition before afterState -> Type where
  R277RightLifecycleVeto :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {left, right : name} ->
    {before, afterState : SystemState name key value world error} -> {edge : Transition before afterState} ->
    (0 lifecycle : isLifecycleAction (transitionAction edge) = True) ->
    (0 notPaper : Not (O19OwnedPaperLabel right (transitionAction edge) (transitionTag edge))) ->
    R277RightCoreVeto nameEq keyEq left right edge
  R277RightControlVeto :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {left, right : name} ->
    {before, afterState : SystemState name key value world error} -> {edge : Transition before afterState} ->
    (controlled : name) -> {action : Action name key value world error} ->
    (control : O19LocalControl controlled action) ->
    (0 row : R264ControlRow nameEq keyEq (ChildOf right) controlled control edge) ->
    (0 alias : controlled = left) -> R277RightCoreVeto nameEq keyEq left right edge
