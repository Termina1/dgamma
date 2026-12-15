module DGamma.CP5L3R42NonRootProjected

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R42RootCellFields
import DGamma.CP5L3R42RootProjection
import Decidable.Equality

%default total
%unbound_implicits off

||| A present cell ruled out as a root projects to no root incarnation.
public export
0 l3r42NonRootProjected :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (actor : name) -> (state : SystemState name key value world error) ->
  (cell : Fiber name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry state) = Just cell ->
  Not (fiberParent cell = Root) ->
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry state)) = Nothing
l3r42NonRootProjected nameEq actor state (MkFiber _ Root _ _ _) found notRoot = void (notRoot Refl)
l3r42NonRootProjected nameEq actor state (MkFiber _ (ChildOf _) _ _ _) found notRoot = cong l3r42RootProjection found
