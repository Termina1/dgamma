module DGamma.CP5L3R15AfterChildTwoRetires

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
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Carry either sibling's retire backwards through the real inner block.
||| Every skipped native edge is accompanied by its own exclusion proof.
public export
0 l3r15AfterChildTwoRetires : (side, second : Bool) -> ChildRetiresBeforeRecovery 0 (if second then 2 else 1)
  (cutTape (l3r15PopCursor (l3r15ChildTwoCursor side)))
l3r15AfterChildTwoRetires side second =
  l3r15RetireLater 0 (if second then 2 else 1) (l3r15PopCursor (l3r15ChildTwoCursor side))
    (rewrite l3r15RootSecondTag side in Refl) $
  l3r15RetireLater 0 (if second then 2 else 1) (l3r15PopCursor (l3r15PopCursor (l3r15ChildTwoCursor side)))
    (rewrite l3r15RootFinishTag side in Refl) $
  l3r15RetireLater 0 (if second then 2 else 1) (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15ChildTwoCursor side)))) Refl $
  l3r15RetireLater 0 (if second then 2 else 1) (l3r15ChildThreeCursor side) Refl $
  l3r15RetireLater 0 (if second then 2 else 1) (l3r15PopCursor (l3r15ChildThreeCursor side))
    (rewrite l3r15InnerFirstTag side in Refl) $
  l3r15RetireLater 0 (if second then 2 else 1) (l3r15PopCursor (l3r15PopCursor (l3r15ChildThreeCursor side)))
    (rewrite l3r15InnerFinishTag side in Refl) $
  l3r15RetireLater 0 (if second then 2 else 1) (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15ChildThreeCursor side)))) Refl $
  l3r15SiblingTailRetirement side second
