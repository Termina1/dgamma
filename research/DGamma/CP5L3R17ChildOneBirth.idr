module DGamma.CP5L3R17ChildOneBirth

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
import DGamma.CP5L3R15ChildOneCursor
import DGamma.CP5L3R15ChildOneYield
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R17ChildOnePrefix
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

||| 1@2 is a native yield of 0@0, at root program slot zero and tag zero.
public export
0 l3r17ChildOneBirth : (side : Bool) ->
  L3R17GeneratedBirth l3r14CrossedProtocol (l3r15FixtureCursor side)
    1 2 0 0 0 0 (l3r7FixtureComponent 1)
l3r17ChildOneBirth side = MkL3R17GeneratedBirth _ (l3r15ChildOneCursor side)
  [(0, MkRegistrationGeneration 0 0)] (l3r17ChildOnePrefix side) Refl (LTESucc LTEZero)
  (l3r15ChildOneYield side) (MkL3R17PendingSlot [] Refl Refl) Refl
