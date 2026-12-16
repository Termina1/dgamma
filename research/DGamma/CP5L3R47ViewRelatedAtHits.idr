module DGamma.CP5L3R47ViewRelatedAtHits

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R47RenameView
import DGamma.CP5L3R47RenameViewProviders
import DGamma.Metatheory
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| Two literal Just readbacks expose the CP3 view relation. The guards are
||| observations of their computations, not assumed related views.
public export
0 l3r47ViewRelatedAtHits :
  {name, key : Type} -> {deps : List key} ->
  (raw : NameBijection name) -> {left, right : Maybe (View name deps)} ->
  map (l3r47RenameView raw) left = right ->
  (viewL, viewR : View name deps) -> left = Just viewL -> right = Just viewR ->
  ViewRelatedBy raw viewL viewR
l3r47ViewRelatedAtHits {name} {deps} raw transport viewL viewR hitsL hitsR =
  replace {p = \view : View name deps => ViewRelatedBy raw viewL view}
    (justInjective (trans (sym (cong (map (l3r47RenameView raw)) hitsL)) (trans transport hitsR)))
    (l3r47RenameViewProviders raw viewL)
