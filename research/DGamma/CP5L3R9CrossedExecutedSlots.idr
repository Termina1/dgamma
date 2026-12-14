module DGamma.CP5L3R9CrossedExecutedSlots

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
import DGamma.CP5L3R9CrossedEdgeReadback
import DGamma.CP5L3R9CrossedRootCursor
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On both physical tapes the two Inserts preserve their pending cursors.
||| The separate native L-Iter edges really consume the respective heads.
||| Tags at the Inserts are not themselves callback occurrences.
export
0 l3r9CrossedExecutedSlots : (order : Bool) ->
  map (l3r9CrossedRootCursor order) [2, 3, 4, 5] =
    [ Just (False, OInsertTag, Just ([Just 0, Just 1, Nothing], [Just 0, Just 1, Nothing]),
        Just ([Just 0, Just 1, Nothing], [Just 0, Just 1, Nothing])),
      Just (True, LIterTag, Just ([Just 0, Just 1, Nothing], [Just 0, Just 1, Nothing]),
        Just ([Just 0, Just 1, Nothing], [Just 1, Nothing])),
      Just (False, OInsertTag, Just ([Just 0, Just 1, Nothing], [Just 1, Nothing]),
        Just ([Just 0, Just 1, Nothing], [Just 1, Nothing])),
      Just (True, LIterTag, Just ([Just 0, Just 1, Nothing], [Just 1, Nothing]),
        Just ([Just 0, Just 1, Nothing], [Nothing])) ]
l3r9CrossedExecutedSlots False = Refl
l3r9CrossedExecutedSlots True = Refl
