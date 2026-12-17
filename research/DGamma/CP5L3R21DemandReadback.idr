module DGamma.CP5L3R21DemandReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R21DemandStamps
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The complete final-registry demand roster: no root and no missing or
||| supplied extra candidate. The two retained birth stamps actually differ.
public export
0 l3r21DemandReadback : (side : Bool) ->
  l3r21DemandStamps {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    (the (DecEq Nat) %search)
    (l3r11WordLiveEnvironment {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord side))
    (registry (DPair.fst (l3r21RetainedReach side))) =
      [MkRegistrationGeneration (if side then 2 else 1) (if side then 5 else 3)]
l3r21DemandReadback False = Refl
l3r21DemandReadback True = Refl
