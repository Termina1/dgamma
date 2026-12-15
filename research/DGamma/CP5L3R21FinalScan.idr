module DGamma.CP5L3R21FinalScan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11CheckedWordLive
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Both final generation environments come from the full native scan
||| starting at the empty generation environment, not from either map.
public export
0 l3r21FinalScan : (side : Bool) ->
  (last : Nat ** GenerationTraceScan (the (DecEq Nat) %search) 0 []
    (cutTape (l3r21RetainedCursor side)) last
    (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord side)))
l3r21FinalScan side = l3r11CheckedWordLive 0 [] (cutWord (l3r21RetainedCursor side))
