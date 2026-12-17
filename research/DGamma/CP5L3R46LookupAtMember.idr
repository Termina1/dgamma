module DGamma.CP5L3R46LookupAtMember

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4ProgressReliance
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the registry's intrinsic unique keys to recover the literal lookup.
public export
0 l3r46LookupAtMember :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (fibers : Registry name key value world error) ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  Elem (Bind actor cell) (registryFibers fibers) ->
  lookupFiber @{nameEq} actor fibers = Just cell
l3r46LookupAtMember nameEq (MkCoeffectContext entries unique) actor cell member =
  lookupEntryFromElem nameEq entries unique member
