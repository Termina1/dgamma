module DGamma.CP5L3R21MovedRows

import DGamma.Calculus
import DGamma.Coeffects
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

||| Inspect both moved raw names in each actual final registry: one is
||| generated, the other absent. No fixed-map endpoint theorem is used.
public export
0 l3r21MovedRows : (side : Bool) ->
  ( lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} (if side then 1 else 2) (registry (DPair.fst (l3r21RetainedReach side))) = Nothing,
    map (fiberParent {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void})
      (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} (if side then 2 else 1) (registry (DPair.fst (l3r21RetainedReach side)))) = Just (ChildOf 0) )
l3r21MovedRows False = (Refl, Refl)
l3r21MovedRows True = (Refl, Refl)
