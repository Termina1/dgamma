module DGamma.CP5L3R16CrossedInactiveReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R16ExpectedInactive
import DGamma.CP5L3R16InactiveControlView
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read back ordinary control on each actual R7 terminal registry, by
||| one side and actor at a time; all other actor lookups are absent.
public export
0 l3r16CrossedInactiveReadback : (side : Bool) -> (actor : Nat) ->
  l3r16InactiveControlView (lookupFiber @{the (DecEq Nat) %search} actor
    (registry (DPair.fst (l3r7FixtureReach side)))) = l3r16ExpectedInactive actor
l3r16CrossedInactiveReadback False Z = Refl
l3r16CrossedInactiveReadback False (S Z) = Refl
l3r16CrossedInactiveReadback False (S (S Z)) = Refl
l3r16CrossedInactiveReadback False (S (S (S Z))) = Refl
l3r16CrossedInactiveReadback False (S (S (S (S _)))) = Refl
l3r16CrossedInactiveReadback True Z = Refl
l3r16CrossedInactiveReadback True (S Z) = Refl
l3r16CrossedInactiveReadback True (S (S Z)) = Refl
l3r16CrossedInactiveReadback True (S (S (S Z))) = Refl
l3r16CrossedInactiveReadback True (S (S (S (S _)))) = Refl
