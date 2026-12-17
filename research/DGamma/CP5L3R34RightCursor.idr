module DGamma.CP5L3R34RightCursor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33RightChecked
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Cursor over the original R33 right tape, not a second run of its word.
public export
0 l3r34RightCursor : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
  [OInsert 0 Root (l3r7FixtureComponent 1), OInsert 4 Root (l3r7FixtureComponent 2),
   LBegin 4, LAdvance 4, LBegin 0, OInsert 2 (ChildOf 0) (l3r7FixtureComponent 3),
   LAdvance 0, LAdvance 0, ORetire 2] (afterRetire l3r33ActualFork)
l3r34RightCursor = MkL3R15Cursor (MkSystemState () emptyContext) (rightTape l3r33ActualFork) l3r33RightChecked
