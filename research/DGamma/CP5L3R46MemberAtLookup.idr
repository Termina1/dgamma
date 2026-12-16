module DGamma.CP5L3R46MemberAtLookup

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The complete finite registry scan contains the literal queried binding.
public export
0 l3r46MemberAtLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (fibers : Registry name key value world error) ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor fibers = Just cell ->
  Elem (Bind actor cell) (registryFibers fibers)
l3r46MemberAtLookup nameEq (MkCoeffectContext entries _) actor cell found =
  lookupEntryElemOpenAnchor nameEq actor entries cell found
