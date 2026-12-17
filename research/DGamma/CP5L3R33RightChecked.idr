module DGamma.CP5L3R33RightChecked

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33LiteralWords
import DGamma.CP5L3R33RetiredFork
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Use the literal right action index without changing the dependent tape.
public export
0 l3r33RightChecked : L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
  [OInsert 0 Root (l3r7FixtureComponent 1), OInsert 4 Root (l3r7FixtureComponent 2),
   LBegin 4, LAdvance 4, LBegin 0, OInsert 2 (ChildOf 0) (l3r7FixtureComponent 3),
   LAdvance 0, LAdvance 0, ORetire 2] (rightTape l3r33ActualFork)
l3r33RightChecked = replace
  {p = \word => L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) word (rightTape l3r33ActualFork)}
  (fst (snd l3r33LiteralWords)) (rightWordChecked l3r33ActualFork)
