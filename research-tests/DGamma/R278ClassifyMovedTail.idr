module DGamma.R278ClassifyMovedTail

import Data.List
import Data.List.Elem
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.R278PrependTailMember
import DGamma.R278ClassifyNativeSite

%default total
%unbound_implicits off

||| Read back the first two positions after the same actual leading list.
public export
0 r278ClassifyMovedTail : {name : Type} -> (leading : List name) ->
  (left, right : name) -> (trailing : List name) ->
  (r278ClassifyNativeSite leading left right trailing
     (r278PrependTailMember leading {trailing = right :: left :: trailing} Here) = O19SiteRight,
   r278ClassifyNativeSite leading left right trailing
     (r278PrependTailMember leading {trailing = right :: left :: trailing} (There Here)) = O19SiteLeft)
r278ClassifyMovedTail [] left right trailing = (Refl, Refl)
r278ClassifyMovedTail (_ :: rest) left right trailing =
  case r278ClassifyMovedTail rest left right trailing of
    (rightAt, leftAt) => (rewrite rightAt in Refl, rewrite leftAt in Refl)
