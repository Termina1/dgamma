module DGamma.CP5L3R47RenameView

import DGamma.Calculus
import DGamma.CP3
import Data.List

%default total
%unbound_implicits off

||| Rename provider names without changing the dependent key spine.
public export
l3r47RenameView : {name, key : Type} -> {deps : List key} ->
  NameBijection name -> View name deps -> View name deps
l3r47RenameView raw EmptyView = EmptyView
l3r47RenameView raw (ProviderView actor rest) =
  ProviderView (renameForward raw actor) (l3r47RenameView raw rest)
