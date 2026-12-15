module DGamma.CP5L3R45ClosedLife

import DGamma.Calculus
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Only two possible shapes of a present quiet/nonfailed fiber, indexed
||| jointly by its actual lifecycle and actual computed target. The target
||| in the active constructor is literally its committed view.
public export
data L3R45ClosedLife :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {deps : List key} -> {provision : CoeffectSpec key} ->
  Lifecycle key value world error name deps provision -> Maybe (View name deps) -> Type where
  QuietClean : {name, key, world, error : Type} -> {value : key -> Type} ->
    {deps : List key} -> {provision : CoeffectSpec key} ->
    L3R45ClosedLife (Inactive {key} {value} {world} {error} {name} {deps} {provision} Nothing) Nothing
  QuietActive : {name, key, world, error : Type} -> {value : key -> Type} ->
    {deps : List key} -> {provision : CoeffectSpec key} ->
    (0 undo : LocalState key value world provision -> LocalState key value world provision) ->
    (0 view : View name deps) -> L3R45ClosedLife (Active {error} undo view) (Just view)
