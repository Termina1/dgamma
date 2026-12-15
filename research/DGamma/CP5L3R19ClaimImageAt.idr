module DGamma.CP5L3R19ClaimImageAt

import DGamma.CP5L3R19ClaimImage
import DGamma.CP5L3R19ClaimLookup
import Data.List.Elem

%default total
%unbound_implicits off

||| Unique keys make every actual edge a specification of its computed
||| image, regardless of the order in which the lookup inspects the batch.
public export
0 l3r19ClaimImageAt :
  {key : (Nat, Nat) -> Nat} -> {claims : List (Nat, Nat)} -> {query : Nat} ->
  (image : (Nat, Nat) -> Nat) ->
  ((a, b : (Nat, Nat)) -> Elem a claims -> Elem b claims -> key a = key b -> a = b) ->
  (seen : L3R19ClaimLookup key claims query) ->
  (edge : (Nat, Nat)) -> Elem edge claims -> key edge = query ->
  l3r19ClaimImage image query seen = image edge
l3r19ClaimImageAt image unique (L3R19ClaimHit picked atPicked located) edge atEdge exact =
  cong image (unique picked edge atPicked atEdge (trans located (sym exact)))
l3r19ClaimImageAt _ _ (L3R19ClaimMiss missing) edge included exact = void (missing edge included exact)
