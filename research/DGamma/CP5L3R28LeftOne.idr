module DGamma.CP5L3R28LeftOne

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R16CrossedInactiveReadback
import DGamma.CP5L3R16ExpectedInactive
import DGamma.CP5L3R16ReadCleanInactive
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Reify left actor 1 with its actual table and observed static fields.
public export
0 l3r28LeftOne : (cell : Fiber Nat Void (const Unit) Unit Void **
  ( lookupFiber @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach False))) = Just cell,
    fiberParent cell = ChildOf 0,
    fiberComponent cell = l3r7FixtureComponent 1))
l3r28LeftOne = case l3r16ReadCleanInactive
  (lookupFiber @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach False))))
  (l3r7FixtureComponent 1) (ChildOf 0) True (l3r16CrossedInactiveReadback False 1) of
    (table ** found) => (MkFiber (l3r7FixtureComponent 1) (ChildOf 0) True table (Inactive Nothing) **
      (found, Refl, Refl))
