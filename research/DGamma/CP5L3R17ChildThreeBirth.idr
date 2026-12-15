module DGamma.CP5L3R17ChildThreeBirth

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
import DGamma.CP5L3R15ChildThreeCursor
import DGamma.CP5L3R15ChildThreeYield
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R17ChildThreePrefix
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

||| 3@8 is a genuine yield of 1@2, at slot 0 and tag 2.
public export
0 l3r17ChildThreeBirth : (side : Bool) ->
  L3R17GeneratedBirth l3r14CrossedProtocol (l3r15FixtureCursor side)
    3 8 1 2 0 2 (l3r7FixtureComponent 3)
l3r17ChildThreeBirth side = MkL3R17GeneratedBirth _ (l3r15ChildThreeCursor side)
  [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2), (2, MkRegistrationGeneration 2 4)]
  (l3r17ChildThreePrefix side) Refl (LTESucc (LTESucc (LTESucc LTEZero))) (l3r15ChildThreeYield side)
  (MkL3R17PendingSlot [] Refl Refl) Refl
