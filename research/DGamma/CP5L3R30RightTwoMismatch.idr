module DGamma.CP5L3R30RightTwoMismatch

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R16InactiveControlView
import DGamma.CP5L3R16ReadCleanInactive
import DGamma.CP5L3R28LeftOne
import DGamma.CP5L3R28RightInactiveReadback
import DGamma.CP5L3R28RightReach
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Components of the actual left actor 1 and right actor 2 have program
||| lengths 2 and 1. No endpoint relation is an input to this obstruction.
public export
0 l3r30RightTwoMismatch :
  Not (map (fiberComponent {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void})
    (lookupFiber @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach False)))) =
    map (fiberComponent {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void})
    (lookupFiber @{the (DecEq Nat) %search} 2 (registry (DPair.fst l3r28RightReach))))
l3r30RightTwoMismatch equal = case l3r28LeftOne of
  (leftCell ** (leftFound, _, leftComponent)) => case l3r16ReadCleanInactive
    (lookupFiber @{the (DecEq Nat) %search} 2 (registry (DPair.fst l3r28RightReach)))
    (l3r7FixtureComponent 2) (ChildOf 0) True (l3r28RightInactiveReadback 2) of
      (_ ** rightFound) => different (trans (sym leftComponent) (justInjective
        (trans (sym (cong (map fiberComponent) leftFound)) (trans equal (cong (map fiberComponent) rightFound)))))
  where
    0 different : l3r7FixtureComponent 1 = l3r7FixtureComponent 2 -> Void
    different equalComponents = case cong (\comp => length (componentProgram comp)) equalComponents of Refl impossible
