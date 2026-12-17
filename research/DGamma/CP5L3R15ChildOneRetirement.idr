module DGamma.CP5L3R15ChildOneRetirement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14RecoveryActor
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15CursorTag
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R15ChildOneCursor
import DGamma.CP5L3R15ChildTwoCursor
import DGamma.CP5L3R15ChildThreeCursor
import DGamma.CP5L3R15RootFirstTag
import DGamma.CP5L3R15RootSecondTag
import DGamma.CP5L3R15RootFinishTag
import DGamma.CP5L3R15InnerFirstTag
import DGamma.CP5L3R15InnerFinishTag
import DGamma.CP5L3R15RetireLater
import DGamma.CP5L3R15SiblingTailRetirement
import DGamma.CP5L3R15AfterChildTwoRetires
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The first birth has two more exact skips than the shared inner prefix:
||| a tag-certified root Iter and the second child's insertion.
public export
0 l3r15ChildOneRetirement : (side : Bool) -> ChildRetiresBeforeRecovery 0 1
  (cutTape (l3r15PopCursor (l3r15ChildOneCursor side)))
l3r15ChildOneRetirement side =
  l3r15RetireLater 0 1 (l3r15PopCursor (l3r15ChildOneCursor side))
    (rewrite l3r15RootFirstTag side in Refl) $
  l3r15RetireLater 0 1 (l3r15ChildTwoCursor side) Refl $
  l3r15AfterChildTwoRetires side False
