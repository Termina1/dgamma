module DGamma.CP5L3R11CrossedInertGuards

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11InertFiberReadback
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read endpoint-only guards for actors 2 and 3. No scanner evidence is
||| involved in either of these observations.
public export
0 l3r11CrossedInertGuards : (side, third : Bool) ->
  ( isJust (l3r11InertFiberReadback
      (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} (if third then 3 else 2) (registry (DPair.fst (l3r7FixtureReach side))))) = True,
    hasChild {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} (if third then 3 else 2) (registry (DPair.fst (l3r7FixtureReach side))) = False)
l3r11CrossedInertGuards False False = (Refl, Refl)
l3r11CrossedInertGuards False True = (Refl, Refl)
l3r11CrossedInertGuards True False = (Refl, Refl)
l3r11CrossedInertGuards True True = (Refl, Refl)
