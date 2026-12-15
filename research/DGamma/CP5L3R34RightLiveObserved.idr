module DGamma.CP5L3R34RightLiveObserved

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R17ReadLiveTail
import DGamma.CP5L3R21ExactCut
import DGamma.CP5L3R21ResidentOwnOpening
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33AppendChecked
import DGamma.CP5L3R33LiteralWords
import DGamma.CP5L3R33ReadCheckedPrefix
import DGamma.CP5L3R33RetireBeforeBegin
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33RightChecked
import DGamma.CP5L3R34RightBirthCut
import DGamma.CP5L3R34RightCursor
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Inspect all three native target registries after the right birth,
||| including the actual ORetire target. Retirement does not erase the row.
public export
0 l3r34RightLiveObserved : isJust (l3r17ReadLiveTail
  {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
  (the (DecEq Nat) %search) 2
  (cutTape (l3r15PopCursor (DPair.fst (DPair.snd l3r34RightBirthCut))))) = True
l3r34RightLiveObserved = Refl
