module DGamma.CP5L3R30CheckedCount

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| The physical edge count comes from the independently checked word.
public export
0 l3r30CheckedCount :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {tape : Transitions first end} -> L3R7CheckedWord nameEq keyEq ops tape ->
  transitionCount tape = length ops
l3r30CheckedCount L3R7CheckedEnd = Refl
l3r30CheckedCount (L3R7CheckedNext _ _ _ _ _ rest) = cong S (l3r30CheckedCount rest)
