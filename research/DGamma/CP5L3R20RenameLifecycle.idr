module DGamma.CP5L3R20RenameLifecycle

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R20RenameView

%default total
%unbound_implicits off

public export
0 l3r20RenameLifecycle : {name, key, world, error : Type} -> {value : key -> Type} ->
  {deps : List key} -> {provision : CoeffectSpec key} ->
  {old, new : NameBijection name} ->
  (0 forward : (actor : name) -> renameForward old actor = renameForward new actor) ->
  {left, right : Lifecycle key value world error name deps provision} ->
  LifecycleRelatedBy old left right -> LifecycleRelatedBy new left right
l3r20RenameLifecycle _ (RenamedInactive same) = RenamedInactive same
l3r20RenameLifecycle forward (RenamedReloading remaining acc view) =
  RenamedReloading remaining acc (l3r20RenameView forward view)
l3r20RenameLifecycle {error} forward (RenamedActive acc view) =
  RenamedActive {error = error} acc (l3r20RenameView forward view)
l3r20RenameLifecycle forward (RenamedUnloading acc view outcome) =
  RenamedUnloading acc (l3r20RenameView forward view) outcome
