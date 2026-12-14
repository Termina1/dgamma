module DGamma.R247LifecycleMarkView

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

public export
data R247LifecycleMarkView :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (selected : name) ->
  {before, afterState : SystemState name key value world error} ->
  (edge : Transition before afterState) -> Maybe Bool -> Type where
  R247NonLifecycle :
    {name, key, world, error : Type} -> {value : key -> Type} -> {selected : name} ->
    {before, afterState : SystemState name key value world error} -> {edge : Transition before afterState} ->
    isLifecycleAction (transitionAction edge) = False -> R247LifecycleMarkView selected edge Nothing
  R247SelectedLifecycle :
    {name, key, world, error : Type} -> {value : key -> Type} -> {selected : name} ->
    {before, afterState : SystemState name key value world error} -> {edge : Transition before afterState} ->
    isLifecycleAction (transitionAction edge) = True -> transitionActor edge = selected ->
    R247LifecycleMarkView selected edge (Just True)
  R247ForeignLifecycle :
    {name, key, world, error : Type} -> {value : key -> Type} -> {selected : name} ->
    {before, afterState : SystemState name key value world error} -> {edge : Transition before afterState} ->
    isLifecycleAction (transitionAction edge) = True -> Not (transitionActor edge = selected) ->
    R247LifecycleMarkView selected edge (Just False)
