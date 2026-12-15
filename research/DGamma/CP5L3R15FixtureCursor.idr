module DGamma.CP5L3R15FixtureCursor

import DGamma.Calculus
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import Decidable.Equality
import DGamma.Coeffects
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import Decidable.Decidable

%default total
%unbound_implicits off

||| The initial cursor retains the exact R7 tape and its checked witness.
public export
0 l3r15FixtureCursor : (side : Bool) ->
  L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (l3r7FixtureWord side) (DPair.fst (l3r7FixtureReach side))
l3r15FixtureCursor side = MkL3R15Cursor (MkSystemState () emptyContext)
  (DPair.fst (DPair.snd (l3r7FixtureReach side))) (DPair.snd (DPair.snd (l3r7FixtureReach side)))
