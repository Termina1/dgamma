module DGamma.CP5L3R28RightCursor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R28RightReach
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native cursor whose suffix indices are those of the new right run.
public export
0 l3r28RightCursor : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
  (l3r7FixtureWord True ++ [ORemove 3, ORemove 1]) (DPair.fst l3r28RightReach)
l3r28RightCursor = MkL3R15Cursor (MkSystemState () emptyContext)
  (DPair.fst (DPair.snd l3r28RightReach)) (DPair.snd (DPair.snd l3r28RightReach))
