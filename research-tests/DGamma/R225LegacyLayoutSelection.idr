module DGamma.R225LegacyLayoutSelection

import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReachedBlocksSpike
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Append the witness to its actual prefix, retaining list positions.
export
legacyUnderPrefix : {name : Type} -> {actor : name} -> {tail : List name} ->
  (leading : List name) -> Elem actor tail -> Elem actor (leading ++ tail)
legacyUnderPrefix [] member = member
legacyUnderPrefix (_ :: rest) member = There (legacyUnderPrefix rest member)

||| The complete target membership adapter: the two moved actors are at
||| their explicit positions, and prefix/suffix actors use their own Elem.
export
0 legacySiteInTarget :
  {name : Type} -> {sourceOrder, targetOrder : List name} ->
  (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) -> {actor : name} ->
  O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) actor ->
  Elem actor targetOrder
legacySiteInTarget {actor} swap site = replace {p = Elem actor} (sym (actorAfterExact swap))
  (case site of
    O19SiteBefore member => keepFront (actorPrefix swap) (actorRight swap :: actorLeft swap :: actorSuffix swap) member
    O19SiteRight => legacyUnderPrefix (actorPrefix swap) Here
    O19SiteLeft => legacyUnderPrefix (actorPrefix swap) (There Here)
    O19SiteAfter member => legacyUnderPrefix (actorPrefix swap) (There (There member)))
  where
    keepFront : (leading, trailing : List name) -> Elem actor leading -> Elem actor (leading ++ trailing)
    keepFront [] trailing member = void (uninhabited member)
    keepFront (_ :: rest) trailing Here = Here
    keepFront (head :: rest) trailing (There member) = There (keepFront rest trailing member)
