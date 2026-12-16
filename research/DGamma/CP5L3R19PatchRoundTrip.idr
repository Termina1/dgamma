module DGamma.CP5L3R19PatchRoundTrip

import DGamma.CP5L3R19ClaimImage
import DGamma.CP5L3R19ClaimImageAt
import DGamma.CP5L3R19ClaimLookup
import DGamma.CP5L3R19FindClaim
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| One inverse direction, for either orientation. On a hit, unique keys
||| on the reverse side recover the same edge. On a miss, closure rules
||| out a reverse hit before either lookup falls back to identity.
public export
0 l3r19PatchRoundTrip : (natEq : DecEq Nat) -> (claims : List (Nat, Nat)) ->
  (key, image : (Nat, Nat) -> Nat) ->
  ((a, b : (Nat, Nat)) -> Elem a claims -> Elem b claims -> image a = image b -> a = b) ->
  ((edge : (Nat, Nat)) -> Elem edge claims -> (cover : (Nat, Nat) ** (Elem cover claims, key cover = image edge))) ->
  (query : Nat) ->
  l3r19ClaimImage key
    (l3r19ClaimImage image query (l3r19FindClaim natEq key claims query))
    (l3r19FindClaim natEq image claims
      (l3r19ClaimImage image query (l3r19FindClaim natEq key claims query))) = query
l3r19PatchRoundTrip natEq claims key image unique closed query =
  observe (l3r19FindClaim natEq key claims query)
  where
    0 reverseMiss : ((edge : (Nat, Nat)) -> Elem edge claims -> Not (key edge = query)) ->
      (back : L3R19ClaimLookup image claims query) -> l3r19ClaimImage key query back = query
    reverseMiss _ (L3R19ClaimMiss _) = Refl
    reverseMiss missing (L3R19ClaimHit edge at exact) = case closed edge at of
      (covered ** (inBatch, atKey)) => void (missing covered inBatch (trans atKey exact))

    0 observe : (seen : L3R19ClaimLookup key claims query) ->
      l3r19ClaimImage key (l3r19ClaimImage image query seen)
        (l3r19FindClaim natEq image claims (l3r19ClaimImage image query seen)) = query
    observe (L3R19ClaimHit edge at exact) =
      trans (l3r19ClaimImageAt key unique (l3r19FindClaim natEq image claims (image edge)) edge at Refl) exact
    observe (L3R19ClaimMiss missing) = reverseMiss missing (l3r19FindClaim natEq image claims query)
