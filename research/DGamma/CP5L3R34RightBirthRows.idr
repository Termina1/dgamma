module DGamma.CP5L3R34RightBirthRows

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R21ExactCut
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R34RightBirthCut
import DGamma.CP5L3R34RightCursor
import Data.List
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Only the two external generations are live at the right insertion cut.
public export
0 l3r34RightBirthRows : DPair.fst l3r34RightBirthCut =
  [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1)]
l3r34RightBirthRows = Refl
