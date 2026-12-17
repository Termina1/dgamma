module DGamma.CP5L3R22ParentBoundary

import DGamma.Calculus

%default total
%unbound_implicits off

||| Only a new Begin, Unload, removal or reinsertion of this exact raw owner
||| can replace or invalidate an activation marker's generation interval.
public export
data L3R22ParentBoundary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  name -> Action name key value world error -> Type where
  L3R22BoundaryBegin : {name, key, world, error : Type} -> {value : key -> Type} -> {parent : name} -> L3R22ParentBoundary {name} {key} {world} {error} {value} parent (LBegin parent)
  L3R22BoundaryUnload : {name, key, world, error : Type} -> {value : key -> Type} -> {parent : name} -> L3R22ParentBoundary {name} {key} {world} {error} {value} parent (LUnload parent)
  L3R22BoundaryRemove : {name, key, world, error : Type} -> {value : key -> Type} -> {parent : name} -> L3R22ParentBoundary {name} {key} {world} {error} {value} parent (ORemove parent)
  L3R22BoundaryInsert : {name, key, world, error : Type} -> {value : key -> Type} -> {parent : name} -> {role : Parent name} -> {component : Component key value world error} -> L3R22ParentBoundary {name} {key} {world} {error} {value} parent (OInsert parent role component)
