module DGamma.CP5L3R9CrossedRootCursor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R8YieldCursorAt
import DGamma.CP5L3R9CrossedEdgeReadback
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect whether one native edge is a root Insert-of-child or root
||| Advance, and read the root cursor immediately before and afterward.
public export
0 l3r9CrossedRootCursor : (order : Bool) -> Nat ->
  Maybe (Bool, RuleTag, Maybe (List (Maybe Nat), List (Maybe Nat)), Maybe (List (Maybe Nat), List (Maybe Nat)))
l3r9CrossedRootCursor order ordinal = case l3r9CrossedEdgeReadback order ordinal of
  Just (OInsert _ (ChildOf Z) _, tag, before, afterState) =>
    Just (False, tag, l3r8YieldCursorAt (the (DecEq Nat) %search) Z before, l3r8YieldCursorAt (the (DecEq Nat) %search) Z afterState)
  Just (LAdvance Z, tag, before, afterState) =>
    Just (True, tag, l3r8YieldCursorAt (the (DecEq Nat) %search) Z before, l3r8YieldCursorAt (the (DecEq Nat) %search) Z afterState)
  _ => Nothing
