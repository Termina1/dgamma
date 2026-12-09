module DGamma.CP5R216ProjectionOrder

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5O19StableMappedOrderSpike
import DGamma.CP5O20SupportedReferenceSpike
import DGamma.CP5R216RightReleaseRanges
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

0 noBeforeUniqueHead : {a : Type} -> {x, y : a} -> {tail : List a} -> Not (Elem y tail) -> BeforeIn x y (y :: tail) -> Void
noBeforeUniqueHead absent (BeforeHere later) = absent later
noBeforeUniqueHead absent (BeforeThere earlier) = absent (laterMember earlier)
  where
    0 laterMember : {xs : List a} -> BeforeIn x y xs -> Elem y xs
    laterMember (BeforeHere after) = There after
    laterMember (BeforeThere later) = There (laterMember later)

||| Only forward pair order on the selected subroster is necessary. A
||| first differing head would have to precede the target's unique head.
export
0 sameRosterFromForwardOrder : {a : Type} -> (idEq : DecEq a) -> (source, target : List a) ->
  UniqueActors source -> UniqueActors target ->
  ((item : a) -> Elem item source -> Elem item target) -> ((item : a) -> Elem item target -> Elem item source) ->
  ((x, y : a) -> BeforeIn x y source -> BeforeIn x y target) -> source = target
sameRosterFromForwardOrder idEq [] [] _ _ to from ordered = Refl
sameRosterFromForwardOrder idEq [] (y :: ys) _ _ to from ordered = void (absurd (from y Here))
sameRosterFromForwardOrder idEq (x :: xs) [] _ _ to from ordered = void (absurd (to x Here))
sameRosterFromForwardOrder idEq (x :: xs) (y :: ys) (DistinctActor xAway xsUnique) (DistinctActor yAway ysUnique) to from ordered =
  case decEq @{idEq} x y of
    Yes Refl => cong (x ::) (sameRosterFromForwardOrder idEq xs ys xsUnique ysUnique
      (\item, member => case to item (There member) of Here => void (xAway member); There found => found)
      (\item, member => case from item (There member) of Here => void (yAway member); There found => found)
      (\earlier, later, before => case ordered earlier later (BeforeThere before) of
        BeforeHere present => void (xAway (firstIn before))
        BeforeThere inside => inside))
    No different => case from y Here of
      Here => void (different Refl)
      There later => void (noBeforeUniqueHead yAway (ordered x y (BeforeHere later)))
  where
    0 firstIn : {before, after : a} -> {items : List a} -> BeforeIn before after items -> Elem before items
    firstIn (BeforeHere _) = Here
    firstIn (BeforeThere later) = There (firstIn later)
