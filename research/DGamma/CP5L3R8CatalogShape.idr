module DGamma.CP5L3R8CatalogShape

import DGamma.Calculus
import DGamma.Coeffects
import Data.List

%default total
%unbound_implicits off

||| Executable necessary observations of a catalog output. Equality of
||| these observations is NOT equality of components or of their callbacks.
public export
l3r8CatalogShape :
  {key, world, error : Type} -> {value : key -> Type} ->
  Component key value world error -> (List key, List key, List (Maybe Nat))
l3r8CatalogShape component =
  ( dependencies (componentDependencies component),
    dependencies (componentProvisions component),
    map registrationYieldTag (componentProgram component))
