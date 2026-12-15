module DGamma.CP5L3R33LiteralWords

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17LocateCursorHead
import DGamma.CP5L3R21ExactCut
import DGamma.CP5L3R21ResidentOwnOpening
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33AppendChecked
import DGamma.CP5L3R33ReadCheckedPrefix
import DGamma.CP5L3R33RetireBeforeBegin
import DGamma.CP5L3R33RetiredFork
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Expose the two original word indices and the physical prefix length.
public export
0 l3r33LiteralWords :
  ( l3r21RetainedWord True =
      [OInsert 0 Root (l3r7FixtureComponent 1), OInsert 4 Root (l3r7FixtureComponent 2),
       LBegin 4, LAdvance 4, LBegin 0, OInsert 2 (ChildOf 0) (l3r7FixtureComponent 3),
       LAdvance 0, LAdvance 0, LBegin 2, LAdvance 2],
    prefixActions l3r33ActualFork ++ [ORetire 2] =
      [OInsert 0 Root (l3r7FixtureComponent 1), OInsert 4 Root (l3r7FixtureComponent 2),
       LBegin 4, LAdvance 4, LBegin 0, OInsert 2 (ChildOf 0) (l3r7FixtureComponent 3),
       LAdvance 0, LAdvance 0, ORetire 2],
    transitionCount (forkPrefix l3r33ActualFork) = 8 )
l3r33LiteralWords = (Refl, Refl, Refl)
