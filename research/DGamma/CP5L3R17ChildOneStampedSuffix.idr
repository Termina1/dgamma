module DGamma.CP5L3R17ChildOneStampedSuffix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CheckedWordLive
import DGamma.CP5L3R11CrossedLiveWord
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R15ChildOneCursor
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R15PopCursor
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Certify the same suffix used by the resident frame with the native
||| generation scan. Its output still has the very same 1@2 stamp.
public export
0 l3r17ChildOneStampedSuffix : (side : Bool) ->
  (last : Nat ** GenerationTraceScan (the (DecEq Nat) %search) 3
    [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2)]
    (cutTape (l3r15PopCursor (l3r15ChildOneCursor side))) last
    [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
     (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)])
l3r17ChildOneStampedSuffix side = case l3r11CheckedWordLive 3
  [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2)]
  (cutWord (l3r15PopCursor (l3r15ChildOneCursor side))) of
    (last ** scanned) => (last ** replace {p = GenerationTraceScan (the (DecEq Nat) %search) 3
      [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2)]
      (cutTape (l3r15PopCursor (l3r15ChildOneCursor side))) last}
      (l3r11CrossedLiveWord side) scanned)
