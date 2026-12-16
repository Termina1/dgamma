module DGamma.L2R82WordCatalog

import Data.List
import DGamma.Calculus
import DGamma.L2R5RootCatalog

%default total
%unbound_implicits off

||| Scan a literal action word at a physical starting ordinal. The same
||| classifier is used by the native catalog, including the payload.
public export
wordCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  Nat -> List (Action name key value world error) -> List (RootCatalogEntry name key world error value)
wordCatalog offset [] = []
wordCatalog offset (action :: rest) = rootCatalogStep offset action (wordCatalog (S offset) rest)
