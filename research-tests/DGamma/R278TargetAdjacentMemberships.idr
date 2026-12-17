module DGamma.R278TargetAdjacentMemberships

import Data.List
import Data.List.Elem
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.R278PrependTailMember
import DGamma.R278ClassifyNativeSite
import DGamma.R278ClassifyMovedTail
import DGamma.R278TargetSite

%default total
%unbound_implicits off

||| The actual adjacent right/left memberships are the first/second tail
||| positions after actorPrefix, transported back through actorAfterExact.
||| Retain the two classifications at those very membership witnesses.
public export
0 r278TargetAdjacentMemberships : {name : Type} -> {sourceOrder, targetOrder : List name} ->
  (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  (rightIn : Elem (actorRight swap) targetOrder ** leftIn : Elem (actorLeft swap) targetOrder **
    (r278TargetSite swap rightIn = O19SiteRight, r278TargetSite swap leftIn = O19SiteLeft))
r278TargetAdjacentMemberships swap =
  case r278ClassifyMovedTail (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) of
    (rightAt, leftAt) =>
      (replace {p = Elem (actorRight swap)} (sym (actorAfterExact swap)) nativeRight **
       replace {p = Elem (actorLeft swap)} (sym (actorAfterExact swap)) nativeLeft **
       (trans (cong (r278ClassifyNativeSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap))
          (roundTrip (actorAfterExact swap) nativeRight)) rightAt,
        trans (cong (r278ClassifyNativeSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap))
          (roundTrip (actorAfterExact swap) nativeLeft)) leftAt))
  where
    0 nativeRight : Elem (actorRight swap) (actorPrefix swap ++ (actorRight swap :: actorLeft swap :: actorSuffix swap))
    nativeRight = r278PrependTailMember (actorPrefix swap) {trailing = actorRight swap :: actorLeft swap :: actorSuffix swap} Here
    0 nativeLeft : Elem (actorLeft swap) (actorPrefix swap ++ (actorRight swap :: actorLeft swap :: actorSuffix swap))
    nativeLeft = r278PrependTailMember (actorPrefix swap) {trailing = actorRight swap :: actorLeft swap :: actorSuffix swap} (There Here)
    0 roundTrip : {selected : name} -> {a, b : List name} -> (same : a = b) -> (member : Elem selected b) ->
      replace {p = Elem selected} same (replace {p = Elem selected} (sym same) member) = member
    roundTrip Refl member = Refl
