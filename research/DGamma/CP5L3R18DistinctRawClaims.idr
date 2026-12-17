module DGamma.CP5L3R18DistinctRawClaims

import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| A finite disjointness certificate, not a total bijection or an endpoint
||| proof. The claim list might cover only a strict subset of the live rows.
public export
data L3R18DistinctRawClaims : List (Nat, Nat) -> Type where
  L3R18NoClaims : L3R18DistinctRawClaims []
  L3R18AddClaim : {left, right : Nat} -> {remaining : List (Nat, Nat)} ->
    (0 sourceFresh : Not (Elem left (map fst remaining))) ->
    (0 targetFresh : Not (Elem right (map snd remaining))) ->
    L3R18DistinctRawClaims remaining -> L3R18DistinctRawClaims ((left, right) :: remaining)
