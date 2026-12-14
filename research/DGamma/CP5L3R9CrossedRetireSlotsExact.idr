module DGamma.CP5L3R9CrossedRetireSlotsExact

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R8FiberYieldCursor
import DGamma.CP5L3R8YieldCursorAt
import DGamma.CP5L3R9CrossedControlWord
import DGamma.CP5L3R9CrossedEdgeReadback
import DGamma.CP5L3R9CrossedRetireSlotReadback
import DGamma.CP5L3R9CrossedRootCursor
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| At the two aligned physical retirement sites, the native iterator slots
||| cross. Each site is the only retirement of its stamp in its own word.
||| The observation is independent of any claim that these are accepted
||| original O21 arguments or hold under an inhabited A9 record.
export
0 l3r9CrossedRetireSlotsExact :
  (map (l3r9CrossedRetireSlotReadback False) [12, 13] =
     [Just (MkRegistrationGeneration 1 2, 3, Just 0), Just (MkRegistrationGeneration 2 4, 5, Just 1)],
   map (l3r9CrossedRetireSlotReadback True) [12, 13] =
     [Just (MkRegistrationGeneration 2 4, 5, Just 1), Just (MkRegistrationGeneration 1 2, 3, Just 0)])
l3r9CrossedRetireSlotsExact = (Refl, Refl)
