module DGamma.CP5L3R21RetainedCursor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

public export
0 l3r21RetainedCursor : (side : Bool) ->
  L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (l3r21RetainedWord side) (DPair.fst (l3r21RetainedReach side))
l3r21RetainedCursor side = MkL3R15Cursor (MkSystemState () emptyContext)
  (DPair.fst (DPair.snd (l3r21RetainedReach side))) (DPair.snd (DPair.snd (l3r21RetainedReach side)))
