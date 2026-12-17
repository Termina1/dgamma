module DGamma.CP5L3R17ChildTwoBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedCatalog
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14YieldEvidence
import DGamma.CP5L3R14YieldFromObserved
import DGamma.CP5L3R15ChildTwoCursor
import DGamma.CP5L3R15ChildTwoYield
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R17ChildTwoPrefix
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17PendingSlot
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| 2@4 is a genuine yield of 0@0, at slot 1 and tag 1.
public export
0 l3r17ChildTwoBirth : (side : Bool) ->
  L3R17GeneratedBirth l3r14CrossedProtocol (l3r15FixtureCursor side)
    2 4 0 0 1 1 (l3r7FixtureComponent 2)
l3r17ChildTwoBirth side = MkL3R17GeneratedBirth _ (l3r15ChildTwoCursor side)
  [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2)]
  (l3r17ChildTwoPrefix side) Refl (LTESucc LTEZero) (l3r15ChildTwoYield side)
  (MkL3R17PendingSlot (take 1 (componentProgram (l3r7FixtureComponent 0))) Refl Refl) Refl
