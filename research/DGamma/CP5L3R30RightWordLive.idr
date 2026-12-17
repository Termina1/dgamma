module DGamma.CP5L3R30RightWordLive

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11WordLiveEnvironment
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The complete right action word, including both actual removal heads,
||| computes only the live root and the surviving second sibling stamp.
public export
0 l3r30RightWordLive :
  l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 []
    (l3r7FixtureWord True ++ [ORemove 3, ORemove 1]) =
  [(0, MkRegistrationGeneration 0 0), (2, MkRegistrationGeneration 2 4)]
l3r30RightWordLive = Refl
