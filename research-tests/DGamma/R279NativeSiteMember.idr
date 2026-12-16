module DGamma.R279NativeSiteMember

import Data.List
import Data.List.Elem
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.R278PrependTailMember

%default total
%unbound_implicits off

||| Reinsert a target site at its actual list position, independent of how
||| many other positions might have the same actor name.
public export
0 r279NativeSiteMember :
  {name : Type} -> (leading : List name) -> (left, right : name) -> (trailing : List name) ->
  {selected : name} -> O19SwapSite leading left right trailing selected ->
  Elem selected (leading ++ (right :: left :: trailing))
r279NativeSiteMember leading left right trailing (O19SiteBefore member) = include leading member
  where
    0 include : (front : List name) -> Elem selected front -> Elem selected (front ++ (right :: left :: trailing))
    include (_ :: _) Here = Here
    include (_ :: rest) (There later) = There (include rest later)
r279NativeSiteMember leading left right trailing O19SiteRight =
  r278PrependTailMember leading {trailing = right :: left :: trailing} Here
r279NativeSiteMember leading left right trailing O19SiteLeft =
  r278PrependTailMember leading {trailing = right :: left :: trailing} (There Here)
r279NativeSiteMember leading left right trailing (O19SiteAfter member) =
  r278PrependTailMember leading {trailing = right :: left :: trailing} (There (There member))
