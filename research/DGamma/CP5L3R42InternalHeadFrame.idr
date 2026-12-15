module DGamma.CP5L3R42InternalHeadFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R42ForeignRootFrame
import DGamma.CP5L3R42InternalOwnerFrame
import DGamma.CP5L3R42RootProjection
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the given dictionary-aligned checked head, not an arbitrary
||| source/target pair. Internal heads preserve the projection at any key.
public export
0 l3r42InternalHeadFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {before, afterState, end : SystemState name key value world error} ->
  (edge : Transition before afterState) -> {rest : Transitions afterState end} ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge rest) ->
  Not (RootOrchestrationStep nameEq edge) -> (selected : name) ->
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry afterState)) =
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry before))
l3r42InternalHeadFrame {name} {key} {world} {error} {value} {nameEq} {keyEq} {before} {afterState}
    edge aligned notRoot selected = case aligned of
  AlignedStep action tag checked _ _ => case decEq @{nameEq} selected (actionOwner action) of
    No foreignName => l3r42ForeignRootFrame nameEq keyEq selected action foreignName before afterState tag
      (checkedActionProjects nameEq keyEq action before afterState tag checked)
    Yes own => replace {p = \actor =>
        l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry afterState)) =
        l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry before))}
      (sym own) (l3r42InternalOwnerFrame nameEq keyEq before afterState _ action Refl notRoot tag
        (checkedActionProjects nameEq keyEq action before afterState tag checked))
