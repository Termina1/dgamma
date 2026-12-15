module DGamma.R259NeighborView

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import Decidable.Equality

%default total
%unbound_implicits off

public export
data R259NeighborView : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {before, afterState : SystemState name key value world error} ->
  Transition before afterState -> Type where
  R259ActivationNeighbor : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {before, afterState : SystemState name key value world error} ->
    {edge : Transition before afterState} ->
    R259ActivationKind (transitionAction edge) (transitionTag edge) -> R259NeighborView nameEq edge
  R259ExternalNeighbor : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {before, afterState : SystemState name key value world error} ->
    {edge : Transition before afterState} ->
    (0 external : RootOrchestrationStep nameEq edge) -> R259NeighborView nameEq edge
  R259UnsupportedNeighbor : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {before, afterState : SystemState name key value world error} ->
    {edge : Transition before afterState} ->
    (0 internal : Not (RootOrchestrationStep nameEq edge)) ->
    (0 unsupported : r259ReadActivation (transitionAction edge) (transitionTag edge) = Nothing) ->
    R259NeighborView nameEq edge
