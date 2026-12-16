module DGamma.CP5L3R17ChildOnePrefix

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
import DGamma.CP5L3R17CursorPrefix
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actual root Insert and Begin are the entire prefix before 1@2.
||| The live stamp follows from the native Insert, not from either map.
public export
0 l3r17ChildOnePrefix : (side : Bool) ->
  L3R17CursorPrefix (l3r15FixtureCursor side) 2 [(0, MkRegistrationGeneration 0 0)]
    (l3r15ChildOneCursor side)
l3r17ChildOnePrefix side =
  L3R17PrefixNext (l3r15PopCursor (l3r15FixtureCursor side))
    (L3R17PrefixNext (l3r15FixtureCursor side) (L3R17PrefixStart (l3r15FixtureCursor side)))
