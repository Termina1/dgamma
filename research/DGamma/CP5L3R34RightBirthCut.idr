module DGamma.CP5L3R34RightBirthCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R21ExactCut
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R34RightCursor
import Data.List
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Split that cursor at the physical birth site, keeping the native scan.
public export
0 l3r34RightBirthCut :
  (live : GenerationEnvironment Nat **
    cut : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
      [OInsert 2 (ChildOf 0) (l3r7FixtureComponent 3), LAdvance 0, LAdvance 0, ORetire 2]
      (afterRetire l3r33ActualFork) ** L3R17CursorPrefix l3r34RightCursor 5 live cut)
l3r34RightBirthCut = l3r21ExactCut 5 l3r34RightCursor
  (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc LTEZero)))))
