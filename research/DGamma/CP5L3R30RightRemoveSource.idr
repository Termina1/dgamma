module DGamma.CP5L3R30RightRemoveSource

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12CheckedHead
import DGamma.CP5L3R12UnconsCheckedWord
import DGamma.CP5L3R16InactiveControlView
import DGamma.CP5L3R28ReadOwnSuffix
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R28RightRemoveCuts
import DGamma.CP5L3R30RightRemoveOccurrence
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read the actual retired child at the source of the accepted removal edge.
public export
0 l3r30RightRemoveSource :
  l3r16InactiveControlView (lookupFiber @{the (DecEq Nat) %search} 3
    (registry (actionBeforeState (DPair.fst l3r30RightRemoveOccurrence)))) =
  Just (l3r7FixtureComponent 3, ChildOf 1, True, True)
l3r30RightRemoveSource = Refl
