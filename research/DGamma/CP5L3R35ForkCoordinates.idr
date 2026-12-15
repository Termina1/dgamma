module DGamma.CP5L3R35ForkCoordinates

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33RootParents
import DGamma.CP5L3R35CoordinatesAtThreeRows
import DGamma.CP5L3R35GeneratedCoordinates
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exhaust stamped generated queries at each actual fork endpoint.
||| The roster here is the literal roster certified by R33 SameInputs.
public export
0 l3r35ForkCoordinates :
  ( L3R35GeneratedCoordinates {end = DPair.fst (l3r21RetainedReach True)} (the (DecEq Nat) %search)
      [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)] 2 5,
    L3R35GeneratedCoordinates {end = afterRetire l3r33ActualFork} (the (DecEq Nat) %search)
      [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)] 2 5 )
l3r35ForkCoordinates = case l3r33RootParents of
  (rootL0, rootL4, rootR0, rootR4) =>
    (l3r35CoordinatesAtThreeRows rootL0 rootL4, l3r35CoordinatesAtThreeRows rootR0 rootR4)
