module DGamma.R227ContextSites

import DGamma.CP3
import DGamma.Coeffects
import DGamma.CP5O19ReachedBlocksSpike
import Data.List
import Data.List.Elem
import Data.Nat

%default total
%unbound_implicits off

||| Preserve the selected original occurrence when extending the leading list.
public export
0 contextRaiseSite : {name : Type} -> {front, back : List name} -> {left, right, actor : name} ->
  (head : name) -> O19SwapSite front left right back actor ->
  O19SwapSite (head :: front) left right back actor
contextRaiseSite head (O19SiteBefore member) = O19SiteBefore (There member)
contextRaiseSite head O19SiteRight = O19SiteRight
contextRaiseSite head O19SiteLeft = O19SiteLeft
contextRaiseSite head (O19SiteAfter member) = O19SiteAfter member
