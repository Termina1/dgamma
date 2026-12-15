module DGamma.CP5L3R28RightChildThree

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R28RightChildTwo
import DGamma.CP5L3R28RightReach
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Grandchild insertion at the actual Begin of child 1's activation.
public export
0 l3r28RightChildThree : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
  ([OInsert 3 (ChildOf 1) (l3r7FixtureComponent 3), LAdvance 1,
    LAdvance 1, ORetire 3] ++ l3r15CrossedTail True ++ [ORemove 3, ORemove 1]) (DPair.fst l3r28RightReach)
l3r28RightChildThree = l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor l3r28RightChildTwo)))
