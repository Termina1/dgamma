module DGamma.R254DistinctHeadPairExact

import DGamma.R254DistinctHeadPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Any genuine adjacent order swap exposes its two owners as the first
||| mismatch. This uses the order words alone, not selector payloads.
public export
0 r254DistinctHeadPairExact :
  {item : Type} -> (eq : DecEq item) -> (before : List item) -> (left, right : item) ->
  Not (left = right) -> (after : List item) ->
  r254DistinctHeadPair eq (before ++ left :: right :: after) (before ++ right :: left :: after) = Just (left, right)
r254DistinctHeadPairExact eq [] left right distinct after = check (decEq @{eq} left right) Refl
  where
    0 check : (observed : Dec (left = right)) -> decEq @{eq} left right = observed ->
      r254DistinctHeadPair eq (left :: right :: after) (right :: left :: after) = Just (left, right)
    check (Yes same) seen = void (distinct same)
    check (No different) seen = rewrite seen in Refl
r254DistinctHeadPairExact eq (head :: before) left right distinct after = check (decEq @{eq} head head) Refl
  where
    0 check : (observed : Dec (head = head)) -> decEq @{eq} head head = observed ->
      r254DistinctHeadPair eq (head :: (before ++ left :: right :: after))
        (head :: (before ++ right :: left :: after)) = Just (left, right)
    check (No different) seen = void (different Refl)
    check (Yes same) seen = rewrite seen in r254DistinctHeadPairExact eq before left right distinct after
