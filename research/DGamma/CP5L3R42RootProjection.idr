module DGamma.CP5L3R42RootProjection

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R42RootCellFields

%default total
%unbound_implicits off

||| Projection of the actual lookup at one raw key, ignoring lifecycle and tables.
public export
l3r42RootProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  Maybe (Fiber name key value world error) -> Maybe (Component key value world error, Bool)
l3r42RootProjection Nothing = Nothing
l3r42RootProjection (Just cell) = l3r42RootCellFields (fiberParent cell) (fiberComponent cell) (retired cell)
