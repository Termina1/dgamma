module DGamma.CP5L3R42RootCellFields

import DGamma.Calculus

%default total
%unbound_implicits off

||| Only a root contributes static fields; a present generated cell does not.
public export
l3r42RootCellFields : {name, key, world, error : Type} -> {value : key -> Type} ->
  Parent name -> Component key value world error -> Bool ->
  Maybe (Component key value world error, Bool)
l3r42RootCellFields Root component bit = Just (component, bit)
l3r42RootCellFields (ChildOf _) _ _ = Nothing
