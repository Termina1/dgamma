module DGamma.CP5L3R47RenameViewProviders

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R47RenameView
import Data.List

%default total
%unbound_implicits off

||| Forgetting the dependent key spine reads exactly the CP3 view relation.
public export
0 l3r47RenameViewProviders :
  {name, key : Type} -> {deps : List key} ->
  (raw : NameBijection name) -> (view : View name deps) ->
  ViewRelatedBy raw view (l3r47RenameView raw view)
l3r47RenameViewProviders raw EmptyView = Refl
l3r47RenameViewProviders raw (ProviderView actor rest) =
  cong (\names => renameForward raw actor :: names) (l3r47RenameViewProviders raw rest)
