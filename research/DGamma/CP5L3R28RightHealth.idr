module DGamma.CP5L3R28RightHealth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R28RightReach
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native right endpoint after both removals, not the original True end.
public export
0 l3r28RightHealth :
  ( registryWellFormed @{the (DecEq Nat) %search} @{the (DecEq Void) %search} (DPair.fst l3r28RightReach) = True,
    quiet @{the (DecEq Nat) %search} @{the (DecEq Void) %search} (DPair.fst l3r28RightReach) = True,
    noFailedFibers (DPair.fst l3r28RightReach) = True)
l3r28RightHealth = (Refl, Refl, Refl)
