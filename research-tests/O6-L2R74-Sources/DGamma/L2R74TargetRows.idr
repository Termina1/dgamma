module DGamma.L2R74TargetRows

import Data.List
import Data.Maybe
import DGamma.Calculus
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors

%default total
%unbound_implicits off

||| Both contributions to the inherited target: the same-anchor rank
||| and the latest different-anchor birth's exclusive cut.
public export
targetRows : {name, key, world, error : Type} -> {value : key -> Type} ->
  (Nat -> Maybe Nat) -> Maybe Nat -> List (RootCatalogEntry name key world error value) -> Nat
targetRows anchor selected earlier = max
  (fromMaybe 0 selected + length (filter (\e => (==) @{the (Eq (Maybe Nat)) %search} (anchor (catalogOrdinal e)) selected) earlier))
  (fromMaybe 0 (lastReleaseCut (map catalogOrdinal
    (filter (\e => not ((==) @{the (Eq (Maybe Nat)) %search} (anchor (catalogOrdinal e)) selected)) earlier))))
