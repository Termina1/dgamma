module DGamma.CP5L3R22R21DemandMember

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R21DemandReadback
import DGamma.CP5L3R21DemandStamps
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R22R21EventDescriptor
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Conversely, each retained event of this pair is actually demanded by
||| its own final scan, independently of the raw or historical name maps.
public export
0 l3r22R21DemandMember : (side : Bool) ->
  Elem (eventChildGeneration (l3r22R21EventDescriptor side))
    (l3r21DemandStamps {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      (the (DecEq Nat) %search) (l3r11WordLiveEnvironment (the (DecEq Nat) %search) Z [] (l3r21RetainedWord side))
      (registry (DPair.fst (l3r21RetainedReach side))))
l3r22R21DemandMember False = replace {p = Elem (MkRegistrationGeneration 1 3)} (sym (l3r21DemandReadback False)) Here
l3r22R21DemandMember True = replace {p = Elem (MkRegistrationGeneration 2 5)} (sym (l3r21DemandReadback True)) Here
