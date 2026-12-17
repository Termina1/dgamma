module DGamma.CP5L3R15PopCursor

import DGamma.Calculus
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import Decidable.Equality

%default total
%unbound_implicits off

||| Consume only the authentic head; return the very suffix in CheckedNext.
public export
0 l3r15PopCursor : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {action : Action Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  L3R15Cursor nameEq keyEq (action :: word) end -> L3R15Cursor nameEq keyEq word end
l3r15PopCursor (MkL3R15Cursor _ _ (L3R7CheckedNext {middle} _ _ _ _ tail nativeTail)) =
  MkL3R15Cursor middle tail nativeTail
