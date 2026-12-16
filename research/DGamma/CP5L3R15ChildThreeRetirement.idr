module DGamma.CP5L3R15ChildThreeRetirement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14RecoveryActor
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15CursorTag
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R15ChildThreeCursor
import DGamma.CP5L3R15InnerFirstTag
import DGamma.CP5L3R15InnerFinishTag
import DGamma.CP5L3R15RetireNow
import DGamma.CP5L3R15RetireLater
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Two genuine LAdvance edges intervene, respectively Iter and Finish.
||| The next native edge is Child3's retire. Neither skip is a recovery.
public export
0 l3r15ChildThreeRetirement : (side : Bool) -> ChildRetiresBeforeRecovery 1 3
  (cutTape (l3r15PopCursor (l3r15ChildThreeCursor side)))
l3r15ChildThreeRetirement side =
  l3r15RetireLater 1 3 (l3r15PopCursor (l3r15ChildThreeCursor side))
    (rewrite l3r15InnerFirstTag side in Refl) $
  l3r15RetireLater 1 3 (l3r15PopCursor (l3r15PopCursor (l3r15ChildThreeCursor side)))
    (rewrite l3r15InnerFinishTag side in Refl) $
  l3r15RetireNow 1 3 (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15ChildThreeCursor side))))
