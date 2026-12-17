module DGamma.CP5L3R48InstalledAction

import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Only these actions can occur across two installed cuts of one actor.
||| The selected forms constrain the literal action, not an invented phase.
public export
data L3R48InstalledAction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  name -> Action name key value world error -> Type where
  L3R48Foreign : {name, key, world, error : Type} -> {value : key -> Type} ->
    {selected : name} -> {action : Action name key value world error} ->
    Not (selected = actionOwner action) -> L3R48InstalledAction selected action
  L3R48Retire : {name, key, world, error : Type} -> {value : key -> Type} ->
    {selected : name} -> L3R48InstalledAction selected (ORetire {key} {world} {error} {value} selected)
  L3R48Advance : {name, key, world, error : Type} -> {value : key -> Type} ->
    {selected : name} -> L3R48InstalledAction selected (LAdvance {key} {world} {error} {value} selected)
  L3R48Divert : {name, key, world, error : Type} -> {value : key -> Type} ->
    {selected : name} -> L3R48InstalledAction selected (LDivert {key} {world} {error} {value} selected)
  L3R48Leave : {name, key, world, error : Type} -> {value : key -> Type} ->
    {selected : name} -> L3R48InstalledAction selected (LLeave {key} {world} {error} {value} selected)
