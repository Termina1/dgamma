module DGamma.CP5L3R9CrossedTerminalHealth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedProjectedReplay
import DGamma.CP5L3R9CrossedReplayWord
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actual projected terminal states are well formed, quiet, without
||| failures, and have empty computed support on both sides.
export
0 l3r9CrossedTerminalHealth : (order : Bool) ->
  ( registryWellFormed {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} @{the (DecEq Void) %search} (DPair.fst (l3r9CrossedProjectedReplay True order)) = True,
    quiet {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} @{the (DecEq Void) %search} (DPair.fst (l3r9CrossedProjectedReplay True order)) = True,
    noFailedFibers {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      (DPair.fst (l3r9CrossedProjectedReplay True order)) = True,
    supportSet {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} @{the (DecEq Void) %search} (DPair.fst (l3r9CrossedProjectedReplay True order)) = [])
l3r9CrossedTerminalHealth False = (Refl, Refl, Refl, Refl)
l3r9CrossedTerminalHealth True = (Refl, Refl, Refl, Refl)
