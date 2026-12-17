module DGamma.CP5L3R34RightNativeBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14YieldFromObserved
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17PendingSlot
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R34RightBirthCut
import DGamma.CP5L3R34RightBirthRows
import DGamma.CP5L3R34RightBirthYield
import DGamma.CP5L3R34RightCursor
import Data.List
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native right birth 2@5: parent 0@0, whole pending suffix at slot 0,
||| and observed yield tag 2. None is inferred from R32 widths.
public export
0 l3r34RightNativeBirth : L3R17GeneratedBirth l3r14CrossedProtocol l3r34RightCursor
  2 5 0 0 0 2 (l3r7FixtureComponent 3)
l3r34RightNativeBirth = MkL3R17GeneratedBirth _
  (DPair.fst (DPair.snd l3r34RightBirthCut)) (DPair.fst l3r34RightBirthCut)
  (DPair.snd (DPair.snd l3r34RightBirthCut))
  (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 0) l3r34RightBirthRows)
  (LTESucc LTEZero) l3r34RightBirthYield (MkL3R17PendingSlot [] Refl Refl) Refl
