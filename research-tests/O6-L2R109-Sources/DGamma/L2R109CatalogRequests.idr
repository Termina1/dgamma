module DGamma.L2R109CatalogRequests

import Data.List
import DGamma.Calculus
import DGamma.L2R5RootCatalog

%default total
%unbound_implicits off

||| Root catalog projection of a request word. All cells advance the
||| ordinal, but only actual Root Insert actions contribute entries.
public export
catalogRequests : {name, key, world, error : Type} -> {value : key -> Type} -> Nat ->
  List (Action name key value world error, RuleTag) -> List (RootCatalogEntry name key world error value)
catalogRequests _ [] = []
catalogRequests offset ((op, _) :: rest) = rootCatalogStep offset op (catalogRequests (S offset) rest)
