module DGamma.R253WordChoiceMember

import DGamma.R253WordChoices
import DGamma.R253WordCrossing
import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| Native crossings project into the label-only enumeration.
public export
0 r253WordChoiceMember :
  {item : Type} -> {leftOK, rightOK : item -> Bool} -> {before, after : List item} ->
  R253WordCrossing leftOK rightOK before after -> Elem after (r253WordChoices leftOK rightOK before)
r253WordChoiceMember {item} {leftOK} {rightOK} {before} crossing =
  certify before crossing
  where
    0 mapIn : {after : List item} -> (head : item) -> {results : List (List item)} ->
      Elem after results -> Elem (head :: after) (map (head ::) results)
    mapIn head Here = Here
    mapIn head (There member) = There (mapIn head member)

    0 liftIn : (head, next : item) -> (tail : List item) -> {reached : List item} ->
      Elem reached (r253WordChoices leftOK rightOK (next :: tail)) ->
      (observed : Bool) -> (leftOK head && rightOK next) = observed ->
      Elem (head :: reached) (r253WordChoices leftOK rightOK (head :: next :: tail))
    liftIn head next tail member False exact = rewrite exact in mapIn head member
    liftIn head next tail member True exact = rewrite exact in There (mapIn head member)

    0 noStart : {dst : List item} -> R253WordCrossing leftOK rightOK [] dst -> Void
    noStart (R253CrossHere _ _ _ _ _) impossible
    noStart (R253CrossThere _ _) impossible

    0 certify : (src : List item) -> {dst : List item} -> R253WordCrossing leftOK rightOK src dst ->
      Elem dst (r253WordChoices leftOK rightOK src)
    certify [] move = void (noStart move)
    certify [_] (R253CrossThere _ rest) = void (noStart rest)
    certify (_ :: _ :: _) (R253CrossHere left right tail approvedLeft approvedRight) =
      rewrite approvedLeft in rewrite approvedRight in Here
    certify (_ :: next :: tail) (R253CrossThere head rest) =
      liftIn head next tail (certify (next :: tail) rest) (leftOK head && rightOK next) Refl
