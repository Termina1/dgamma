module DGamma.CP5L3R11CrossedOriginalRootGuards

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
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native field observations at the original root. Observe the actual row
||| without imposing equality of owned-table proof terms or entire fibers.
public export
0 l3r11CrossedOriginalRootGuards : (side : Bool) ->
  ( map (\fiber => (fiberParent fiber, retired fiber, fiberComponent fiber))
      (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 0 (registry (DPair.fst (l3r7FixtureReach side)))) = Just (Root, True, l3r7FixtureComponent 0),
    map (\fiber => isInactive (fiberLifecycle fiber))
      (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 0 (registry (DPair.fst (l3r7FixtureReach side)))) = Just True)
l3r11CrossedOriginalRootGuards False = (Refl, Refl)
l3r11CrossedOriginalRootGuards True = (Refl, Refl)
