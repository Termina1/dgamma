module DGamma.CP5L3R17CrossedChildOneLiveTail

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R15ChildOneCursor
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CrossedChildOneTailObserved
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R17ReadLiveTail
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Reify only the certificate returned by the real suffix lookup scan.
public export
0 l3r17CrossedChildOneLiveTail : (side : Bool) ->
  L3R17LiveTail (the (DecEq Nat) %search) 1 (cutTape (l3r15PopCursor (l3r15ChildOneCursor side)))
l3r17CrossedChildOneLiveTail side = present
  (l3r17ReadLiveTail (the (DecEq Nat) %search) 1 (cutTape (l3r15PopCursor (l3r15ChildOneCursor side))))
  (l3r17CrossedChildOneTailObserved side)
  where
    0 present : {answer : Type} -> (observed : Maybe answer) -> (0 readback : isJust observed = True) -> answer
    present (Just resident) _ = resident
    present Nothing Refl impossible
