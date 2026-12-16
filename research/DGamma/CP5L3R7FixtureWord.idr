module DGamma.CP5L3R7FixtureWord

import DGamma.Calculus
import DGamma.CP5L3R7FixtureComponents
import Data.List

%default total
%unbound_implicits off

||| One candidate, with both orderings of the two consecutive native sibling
||| retirements. The root's two actual Iter edges separate the yields; actor 1
||| runs its own iterator and yields actor 3 before actor 3 is retired.
public export
l3r7FixtureWord : Bool -> List (Action Nat Void (const Unit) Unit Void)
l3r7FixtureWord swapRetirements =
  [ OInsert 0 Root (l3r7FixtureComponent 0), LBegin 0,
    OInsert 1 (ChildOf 0) (l3r7FixtureComponent 1), LAdvance 0,
    OInsert 2 (ChildOf 0) (l3r7FixtureComponent 2), LAdvance 0, LAdvance 0,
    LBegin 1, OInsert 3 (ChildOf 1) (l3r7FixtureComponent 3), LAdvance 1,
    LAdvance 1, ORetire 3 ] ++
  (if swapRetirements then [ORetire 2, ORetire 1] else [ORetire 1, ORetire 2]) ++
  [ LLeave 1, LUnload 1, ORetire 0, LLeave 0, LUnload 0 ]
