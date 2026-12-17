module DGamma.CP5L3R15AfterChildThreeDiscipline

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
import DGamma.CP5L3R15NonBirth
import DGamma.CP5L3R15PlainTailDiscipline
import Data.List.Quantifiers
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The remainder after the last insertion is traversed structurally on
||| the checked native word. Neither closure nor a proof-valued row scan is
||| assumed; these constructors classify only the remaining raw syntax.
public export
0 l3r15AfterChildThreeDiscipline : (side : Bool) -> RegistrationDiscipline l3r14CrossedProtocol
  (the (DecEq Nat) %search) (cutTape (l3r15PopCursor (l3r15ChildThreeCursor side)))
l3r15AfterChildThreeDiscipline side = l3r15PlainTailDiscipline l3r14CrossedProtocol
  (cutWord (l3r15PopCursor (l3r15ChildThreeCursor side)))
  (PlainAdvance :: PlainAdvance :: PlainRetire :: remaining side)
  where
    0 remaining : (selected : Bool) -> All L3R15NonBirth (l3r15CrossedTail selected)
    remaining False = [PlainRetire, PlainRetire, PlainLeave, PlainUnload, PlainRetire, PlainLeave, PlainUnload]
    remaining True = [PlainRetire, PlainRetire, PlainLeave, PlainUnload, PlainRetire, PlainLeave, PlainUnload]
