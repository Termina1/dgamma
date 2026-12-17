module DGamma.CP5L3R11CrossedOneTwoParents

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Both crossed raw rows really have parent 0 on both originals. This
||| distinguishes the program conflict from root fixation or raw-parent shape.
public export
0 l3r11CrossedOneTwoParents : (side : Bool) ->
  ( map (fiberParent {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void})
      (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach side)))) = Just (ChildOf 0),
    map (fiberParent {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void})
      (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 2 (registry (DPair.fst (l3r7FixtureReach side)))) = Just (ChildOf 0))
l3r11CrossedOneTwoParents False = (Refl, Refl)
l3r11CrossedOneTwoParents True = (Refl, Refl)
