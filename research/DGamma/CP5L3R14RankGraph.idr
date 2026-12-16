module DGamma.CP5L3R14RankGraph

import DGamma.Calculus
import DGamma.CP5L3R14CatalogRank
import DGamma.CP5L3R14StrictIfRanked
import Data.List.Quantifiers

%default total
%unbound_implicits off

||| Check every tag in every ranked parent signature, including tags never
||| executed in a given tape. The catalog need not be limited to the rows.
public export
L3R14RankGraph : {world, error : Type} -> {value : Void -> Type} ->
  List (List (Maybe Nat), Nat) -> (Nat -> Maybe (Component Void value world error)) -> Type
L3R14RankGraph rows catalog = All
  (\row => All (\tag => l3r14StrictIfRanked (snd row) (l3r14CatalogRank rows catalog tag)) (fst row)) rows
