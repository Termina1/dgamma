module DGamma.CP5L3R33AppendChecked

import DGamma.Calculus
import DGamma.CP5L3R7CheckedWord
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Concatenate exact native words without reexecuting either segment.
public export
0 l3r33AppendChecked : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {xs, ys : List (Action Nat Void (const Unit) Unit Void)} ->
  {first, cut, end : SystemState Nat Void (const Unit) Unit Void} ->
  {left : Transitions first cut} -> {right : Transitions cut end} ->
  L3R7CheckedWord nameEq keyEq xs left -> L3R7CheckedWord nameEq keyEq ys right ->
  L3R7CheckedWord nameEq keyEq (xs ++ ys) (appendTransitions left right)
l3r33AppendChecked L3R7CheckedEnd suffix = suffix
l3r33AppendChecked {ys} {right} (L3R7CheckedNext action tag checked rest tail native) suffix =
  L3R7CheckedNext action tag checked (rest ++ ys) (appendTransitions tail right)
    (l3r33AppendChecked native suffix)
