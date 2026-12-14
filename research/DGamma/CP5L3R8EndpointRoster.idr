module DGamma.CP5L3R8EndpointRoster

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List

%default total
%unbound_implicits off

||| Only this finite union of present original coordinates can require any
||| non-absent control. The right keys are taken back by the accepted map.
public export
l3r8EndpointRoster :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  NameBijection name -> SystemState name key value world error -> SystemState name key value world error -> List name
l3r8EndpointRoster renaming leftEnd rightEnd =
  bindingKeys (bindings (registry leftEnd)) ++ map (renameBackward renaming) (bindingKeys (bindings (registry rightEnd)))
