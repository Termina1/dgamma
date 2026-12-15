module DGamma.CP5L3R19FindClaim

import DGamma.CP5L3R19ClaimLookup
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Pure finite search. Duplicate coordinates are not silently accepted:
||| a separate disjointness check is required before using hits as images.
public export
l3r19FindClaim : DecEq Nat -> (key : (Nat, Nat) -> Nat) -> (claims : List (Nat, Nat)) ->
  (query : Nat) -> L3R19ClaimLookup key claims query
l3r19FindClaim _ _ [] _ = L3R19ClaimMiss (\_, at, _ => absurd at)
l3r19FindClaim natEq key (edge :: rest) query = case decEq @{natEq} (key edge) query of
  Yes exact => L3R19ClaimHit edge Here exact
  No different => case l3r19FindClaim natEq key rest query of
    L3R19ClaimHit picked there exact => L3R19ClaimHit picked (There there) exact
    L3R19ClaimMiss missing => L3R19ClaimMiss (\picked, at, exact => case at of
      Here => different exact
      There later => missing picked later exact)
