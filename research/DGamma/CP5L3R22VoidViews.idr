module DGamma.CP5L3R22VoidViews

import DGamma.Calculus
import DGamma.CP3
import Data.List

%default total
%unbound_implicits off

||| There are no provider coordinates in a typed Void-key view. Prove the
||| view clause independently of lifecycle, retirement, and accumulator.
public export
0 l3r22VoidViews :
  {name : Type} -> (renaming : NameBijection name) ->
  (deps : List Void) -> (left, right : View name deps) -> ViewRelatedBy renaming left right
l3r22VoidViews renaming [] EmptyView EmptyView = Refl
l3r22VoidViews renaming (impossibleKey :: _) _ _ = absurd impossibleKey
