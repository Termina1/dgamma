module DGamma.CP5L3R19ClaimImage

import DGamma.CP5L3R19ClaimLookup

%default total
%unbound_implicits off

||| Interpret one search: a hit uses the opposite coordinate, a miss fixes
||| the queried raw name. No endpoint data is involved in this computation.
public export
l3r19ClaimImage : {key : (Nat, Nat) -> Nat} -> {claims : List (Nat, Nat)} ->
  (image : (Nat, Nat) -> Nat) -> (query : Nat) -> L3R19ClaimLookup key claims query -> Nat
l3r19ClaimImage image _ (L3R19ClaimHit edge _ _) = image edge
l3r19ClaimImage _ query (L3R19ClaimMiss _) = query
