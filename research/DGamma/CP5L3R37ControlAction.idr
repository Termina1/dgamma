module DGamma.CP5L3R37ControlAction

import DGamma.Calculus

%default total
%unbound_implicits off

||| False denotes an orchestrated retirement and True a removal.
public export
l3r37ControlAction :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  Bool -> name -> Action name key value world error
l3r37ControlAction name key world error value False actor = ORetire actor
l3r37ControlAction name key world error value True actor = ORemove actor
