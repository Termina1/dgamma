module DGamma.CP5L3R16WordSiteUnique

import DGamma.CP5L3R10WordSite

%default total
%unbound_implicits off

||| An authentic physical coordinate reads a unique action, independent of
||| proof tokens or other positions carrying equal action values.
public export
0 l3r16WordSiteUnique : {entry : Type} -> {site : Nat} ->
  {word : List entry} -> {left, right : entry} ->
  L3R10WordSite site word left -> L3R10WordSite site word right -> left = right
l3r16WordSiteUnique L3R10WordHead L3R10WordHead = Refl
l3r16WordSiteUnique (L3R10WordTail left) (L3R10WordTail right) = l3r16WordSiteUnique left right
