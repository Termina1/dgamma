module DGamma.R267BundleOrder

import Data.Nat

%default total
%unbound_implicits off

||| Adjacent coordinates, a strict gap, or the first non-increase on
||| the exact image list. A gap does not classify the intervening edges.
public export
data R267BundleOrder : List Nat -> Type where
  R267OrderEnd : R267BundleOrder []
  R267OrderOne : {point : Nat} -> R267BundleOrder [point]
  R267OrderAdjacent : {left, right : Nat} -> {tail : List Nat} ->
    (0 adjacent : S left = right) -> R267BundleOrder (right :: tail) -> R267BundleOrder (left :: right :: tail)
  R267OrderGap : {left, right : Nat} -> {tail : List Nat} ->
    (0 gap : LT (S left) right) -> R267BundleOrder (right :: tail) -> R267BundleOrder (left :: right :: tail)
  R267OrderRefusal : {left, right : Nat} -> {tail : List Nat} ->
    (0 nonIncreasing : LTE right left) -> R267BundleOrder (left :: right :: tail)
