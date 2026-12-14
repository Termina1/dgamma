module DGamma.CP5L3R7FixtureEndpoints

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read the actual endpoint of BOTH native runs. Actor 1 has a real retained
||| raw child 3 and cannot be a childless vestigial entry. Its catalog image
||| differs from actor 2's program even though the ambient world is unchanged.
export
0 l3r7FixtureEndpoints : (order : Bool) ->
  ( registryWellFormed {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} @{the (DecEq Void) %search}
      (DPair.fst (l3r7FixtureReach order)) = True,
    quiet {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} @{the (DecEq Void) %search}
      (DPair.fst (l3r7FixtureReach order)) = True,
    noFailedFibers {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} (DPair.fst (l3r7FixtureReach order)) = True,
    hasChild {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach order))) = True,
    map (fiberParent {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}) (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} 3 (registry (DPair.fst (l3r7FixtureReach order)))) = Just (ChildOf 1),
    map (fiberComponent {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}) (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach order)))) = Just (l3r7FixtureComponent 1),
    map (fiberComponent {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}) (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} 2 (registry (DPair.fst (l3r7FixtureReach order)))) = Just (l3r7FixtureComponent 2),
    Not (l3r7FixtureComponent 1 = l3r7FixtureComponent 2))
l3r7FixtureEndpoints False = (Refl, Refl, Refl, Refl, Refl, Refl, Refl, differentPrograms)
  where
    0 differentPrograms : Not (l3r7FixtureComponent 1 = l3r7FixtureComponent 2)
    differentPrograms exact = case cong (\c => length (componentProgram {key = Void} {value = const Unit} {world = Unit} {error = Void} c)) exact of Refl impossible
l3r7FixtureEndpoints True = (Refl, Refl, Refl, Refl, Refl, Refl, Refl, differentPrograms)
  where
    0 differentPrograms : Not (l3r7FixtureComponent 1 = l3r7FixtureComponent 2)
    differentPrograms exact = case cong (\c => length (componentProgram {key = Void} {value = const Unit} {world = Unit} {error = Void} c)) exact of Refl impossible
