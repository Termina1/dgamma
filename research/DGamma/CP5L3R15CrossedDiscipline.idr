module DGamma.CP5L3R15CrossedDiscipline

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
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R15ChildOneCursor
import DGamma.CP5L3R15ChildOneDiscipline
import DGamma.CP5L3R15CrossedRootRank
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Genuine CP3 discipline on each original tape. The initial cursor's
||| tape is definitionally the R7 original; no transport from a projection.
public export
0 l3r15CrossedDiscipline : (side : Bool) -> RegistrationDiscipline l3r14CrossedProtocol
  (the (DecEq Nat) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))
l3r15CrossedDiscipline side = l3r15DisciplineCons l3r14CrossedProtocol (l3r15FixtureCursor side) l3r15CrossedRootRank $
  l3r15DisciplineCons l3r14CrossedProtocol (l3r15PopCursor (l3r15FixtureCursor side)) () $
  l3r15ChildOneDiscipline side
