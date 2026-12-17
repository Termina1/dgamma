module DGamma.CP5L3R15ChildTwoDiscipline

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R15ChildThreeCursor
import DGamma.CP5L3R15DisciplineCons
import DGamma.CP5L3R15ChildTwoCursor
import DGamma.CP5L3R15ChildTwoYield
import DGamma.CP5L3R15AfterChildTwoDiscipline
import DGamma.CP5L3R15AfterChildTwoRetires
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

public export
0 l3r15ChildTwoDiscipline : (side : Bool) -> RegistrationDiscipline l3r14CrossedProtocol
  (the (DecEq Nat) %search) (cutTape (l3r15ChildTwoCursor side))
l3r15ChildTwoDiscipline side = l3r15DisciplineCons l3r14CrossedProtocol (l3r15ChildTwoCursor side)
  (l3r15ChildTwoYield side, ChildRetiredBeforeParent (l3r15AfterChildTwoRetires side True))
  (l3r15AfterChildTwoDiscipline side)
