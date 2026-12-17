module DGamma.CP5L3R17ChildTwoPrefix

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
import DGamma.CP5L3R15ChildTwoCursor
import DGamma.CP5L3R17ChildOnePrefix
import DGamma.CP5L3R17CursorPrefix
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Continue the native checked prefix exactly to the ChildTwo insertion cut.
public export
0 l3r17ChildTwoPrefix : (side : Bool) ->
  L3R17CursorPrefix (l3r15FixtureCursor side) 4
    [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2)]
    (l3r15ChildTwoCursor side)
l3r17ChildTwoPrefix side =
  L3R17PrefixNext (l3r15PopCursor (l3r15ChildOneCursor side)) (L3R17PrefixNext (l3r15ChildOneCursor side) (l3r17ChildOnePrefix side))
