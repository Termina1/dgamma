module DGamma.R278OriginalSiteMember

import Data.List
import Data.List.Elem
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19GridCertificationSpike
import DGamma.R278PrependTailMember

%default total
%unbound_implicits off

||| Read the original membership of each position. The moved cases preserve
||| the exact sanctioned source memberships; other cases embed the native
||| prefix or suffix member through the actual source order equation.
public export
0 r278OriginalSiteMember : {name : Type} -> {sourceOrder, targetOrder : List name} ->
  (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  Elem (actorLeft swap) sourceOrder -> Elem (actorRight swap) sourceOrder ->
  {owner : name} -> O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) owner ->
  Elem owner sourceOrder
r278OriginalSiteMember swap leftIn rightIn {owner} (O19SiteBefore member) =
  replace {p = Elem owner} (sym (actorBeforeExact swap))
    (fst (o19ElemAppendInjections (actorPrefix swap) (actorLeft swap :: actorRight swap :: actorSuffix swap)) member)
r278OriginalSiteMember swap leftIn rightIn O19SiteRight = rightIn
r278OriginalSiteMember swap leftIn rightIn O19SiteLeft = leftIn
r278OriginalSiteMember swap leftIn rightIn {owner} (O19SiteAfter member) =
  replace {p = Elem owner} (sym (actorBeforeExact swap))
    (r278PrependTailMember (actorPrefix swap) {trailing = actorLeft swap :: actorRight swap :: actorSuffix swap} (There (There member)))
