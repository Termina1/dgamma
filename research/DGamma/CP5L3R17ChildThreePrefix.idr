module DGamma.CP5L3R17ChildThreePrefix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R15ChildTwoCursor
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R15ChildThreeCursor
import DGamma.CP5L3R17ChildTwoPrefix
import DGamma.CP5L3R17CursorPrefix
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Continue the native checked prefix exactly to the ChildThree insertion cut.
public export
0 l3r17ChildThreePrefix : (side : Bool) ->
  L3R17CursorPrefix (l3r15FixtureCursor side) 8
    [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2), (2, MkRegistrationGeneration 2 4)]
    (l3r15ChildThreeCursor side)
l3r17ChildThreePrefix side =
  L3R17PrefixNext (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15ChildTwoCursor side)))) (L3R17PrefixNext (l3r15PopCursor (l3r15PopCursor (l3r15ChildTwoCursor side))) (L3R17PrefixNext (l3r15PopCursor (l3r15ChildTwoCursor side)) (L3R17PrefixNext (l3r15ChildTwoCursor side) (l3r17ChildTwoPrefix side))))
