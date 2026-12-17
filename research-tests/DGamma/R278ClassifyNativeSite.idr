module DGamma.R278ClassifyNativeSite

import Data.List
import Data.List.Elem
import DGamma.CP5O19ReachedBlocksSpike

%default total
%unbound_implicits off

||| Inspect the actual membership spine, not equality of actor names.
||| Transparent here so the constructor-owned moved positions can be read.
public export
0 r278ClassifyNativeSite : {name : Type} -> (leading : List name) -> (left, right : name) ->
  (trailing : List name) -> {selected : name} -> Elem selected (leading ++ (right :: left :: trailing)) ->
  O19SwapSite leading left right trailing selected
r278ClassifyNativeSite [] left right trailing Here = O19SiteRight
r278ClassifyNativeSite [] left right trailing (There Here) = O19SiteLeft
r278ClassifyNativeSite [] left right trailing (There (There member)) = O19SiteAfter member
r278ClassifyNativeSite (_ :: rest) left right trailing Here = O19SiteBefore Here
r278ClassifyNativeSite (_ :: rest) left right trailing (There member) =
  case r278ClassifyNativeSite rest left right trailing member of
    O19SiteBefore earlier => O19SiteBefore (There earlier)
    O19SiteRight => O19SiteRight
    O19SiteLeft => O19SiteLeft
    O19SiteAfter later => O19SiteAfter later
