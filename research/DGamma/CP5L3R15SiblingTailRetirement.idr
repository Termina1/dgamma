module DGamma.CP5L3R15SiblingTailRetirement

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
import DGamma.CP5L3R15RetireNow
import DGamma.CP5L3R15RetireLater
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On the two actual sibling-retire edges, either terminate immediately
||| or move through exactly the other actor's native O-Retire.
public export
0 l3r15SiblingTailRetirement : (side, second : Bool) -> ChildRetiresBeforeRecovery 0 (if second then 2 else 1)
  (cutTape (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15ChildThreeCursor side))))))
l3r15SiblingTailRetirement False False = l3r15RetireNow 0 1
  (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15ChildThreeCursor False)))))
l3r15SiblingTailRetirement True True = l3r15RetireNow 0 2
  (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15ChildThreeCursor True)))))
l3r15SiblingTailRetirement False True = l3r15RetireLater 0 2
  (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15ChildThreeCursor False))))) Refl
  (l3r15RetireNow 0 2
    (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15ChildThreeCursor False)))))))
l3r15SiblingTailRetirement True False = l3r15RetireLater 0 1
  (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15ChildThreeCursor True))))) Refl
  (l3r15RetireNow 0 1
    (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15ChildThreeCursor True)))))))
