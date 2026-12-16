module DGamma.CP5L3R21FinalGuards

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Quiet, healthy native endpoints; the generated child's real raw row is
||| unretired with the expected parent and immutable component.
public export
0 l3r21FinalGuards : (side : Bool) ->
  ( registryWellFormed @{the (DecEq Nat) %search} @{the (DecEq Void) %search}
      (DPair.fst (l3r21RetainedReach side)) = True,
    quiet @{the (DecEq Nat) %search} @{the (DecEq Void) %search}
      (DPair.fst (l3r21RetainedReach side)) = True,
    noFailedFibers (DPair.fst (l3r21RetainedReach side)) = True,
    map (\f => (fiberParent f, retired f, fiberComponent f))
      (lookupFiber @{the (DecEq Nat) %search} (if side then 2 else 1)
        (registry (DPair.fst (l3r21RetainedReach side)))) =
      Just (ChildOf 0, False, l3r7FixtureComponent 3) )
l3r21FinalGuards False = (Refl, Refl, Refl, Refl)
l3r21FinalGuards True = (Refl, Refl, Refl, Refl)
