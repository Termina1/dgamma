module DGamma.CP5L3R15ChildThreeCursor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import Data.List
import Decidable.Equality
import Decidable.Decidable
import DGamma.CP5L3R15ChildTwoCursor

%default total
%unbound_implicits off

public export
0 l3r15ChildThreeCursor : (side : Bool) ->
  L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
    ([OInsert 3 (ChildOf 1) (l3r7FixtureComponent 3), LAdvance 1,
      LAdvance 1, ORetire 3] ++ l3r15CrossedTail side) (DPair.fst (l3r7FixtureReach side))
l3r15ChildThreeCursor side = l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15ChildTwoCursor side))))
