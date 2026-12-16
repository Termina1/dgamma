module DGamma.CP5L3R47RenameViewPrepend

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R47RenameView
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| Successful and failed tail resolutions both commute with adding the head.
public export
0 l3r47RenameViewPrepend :
  {name, key : Type} -> {deps : List key} ->
  (raw : NameBijection name) -> (wanted : key) -> (actor : name) ->
  (tail : Maybe (View name deps)) ->
  map (l3r47RenameView raw) (map (ProviderView {k = wanted} actor) tail) =
  map (ProviderView {k = wanted} (renameForward raw actor)) (map (l3r47RenameView raw) tail)
l3r47RenameViewPrepend raw wanted actor Nothing = Refl
l3r47RenameViewPrepend raw wanted actor (Just _) = Refl
