module DGamma.CP5L3R11CrossedLiveWord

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

||| The two original action words have exactly the same four current stamps.
||| Retire is not Remove, so all three generated births remain current.
public export
0 l3r11CrossedLiveWord : (side : Bool) ->
  l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r7FixtureWord side) =
  [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
   (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)]
l3r11CrossedLiveWord False = Refl
l3r11CrossedLiveWord True = Refl
