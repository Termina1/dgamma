module DGamma.CP5L3R28RightChildOne

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R28RightCursor
import DGamma.CP5L3R28RightReach
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| First child insertion on the checked right tape, after the root Begin.
public export
0 l3r28RightChildOne : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
  ([OInsert 1 (ChildOf 0) (l3r7FixtureComponent 1), LAdvance 0,
    OInsert 2 (ChildOf 0) (l3r7FixtureComponent 2), LAdvance 0, LAdvance 0,
    LBegin 1, OInsert 3 (ChildOf 1) (l3r7FixtureComponent 3), LAdvance 1,
    LAdvance 1, ORetire 3] ++ l3r15CrossedTail True ++ [ORemove 3, ORemove 1]) (DPair.fst l3r28RightReach)
l3r28RightChildOne = l3r15PopCursor (l3r15PopCursor l3r28RightCursor)
