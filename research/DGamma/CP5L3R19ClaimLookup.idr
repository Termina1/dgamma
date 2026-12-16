module DGamma.CP5L3R19ClaimLookup

import Data.List.Elem

%default total
%unbound_implicits off

||| A finite-table observation. The hit's edge is computational; the
||| membership and comparison evidence erase. A miss excludes every edge
||| at this coordinate, not just the first candidate inspected.
public export
data L3R19ClaimLookup : ((Nat, Nat) -> Nat) -> List (Nat, Nat) -> Nat -> Type where
  L3R19ClaimHit : {key : (Nat, Nat) -> Nat} -> {claims : List (Nat, Nat)} -> {query : Nat} ->
    (edge : (Nat, Nat)) -> (0 inBatch : Elem edge claims) ->
    (0 atKey : key edge = query) -> L3R19ClaimLookup key claims query
  L3R19ClaimMiss : {key : (Nat, Nat) -> Nat} -> {claims : List (Nat, Nat)} -> {query : Nat} ->
    (0 missing : (edge : (Nat, Nat)) -> Elem edge claims -> Not (key edge = query)) ->
    L3R19ClaimLookup key claims query
