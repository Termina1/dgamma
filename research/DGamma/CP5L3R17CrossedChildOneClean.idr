module DGamma.CP5L3R17CrossedChildOneClean

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R17CrossedChildOneBits
import DGamma.CP5L3R17CrossedChildOneFramed
import DGamma.CP5L3R17FramedInactiveRead
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read back the exact clean inactive row, retaining its independently
||| obtained table and using the frame for the static fields.
public export
0 l3r17CrossedChildOneClean : (side : Bool) ->
  (table : OwnedTable Void (const Unit) (componentProvisions (l3r7FixtureComponent 1)) **
    lookupFiber @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach side))) =
      Just (MkFiber (l3r7FixtureComponent 1) (ChildOf 0) True table (Inactive Nothing)))
l3r17CrossedChildOneClean side = case l3r17CrossedChildOneFramed side of
  (cell ** (found, component, parent)) => l3r17FramedInactiveRead
    (lookupFiber @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach side))))
    cell found (l3r7FixtureComponent 1) (ChildOf 0) True component parent (fst (l3r17CrossedChildOneBits side))
