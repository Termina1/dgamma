module DGamma.CP5L3R15CrossedTail

import DGamma.Calculus

%default total
%unbound_implicits off

||| Raw suffix shared by the structural cursors. The only branch is the
||| crossed order of the two sibling retirements, as in FixtureWord.
public export
l3r15CrossedTail : Bool -> List (Action Nat Void (const Unit) Unit Void)
l3r15CrossedTail side = (if side then [ORetire 2, ORetire 1] else [ORetire 1, ORetire 2]) ++
  [LLeave 1, LUnload 1, ORetire 0, LLeave 0, LUnload 0]
