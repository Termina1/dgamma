module DGamma.CP5L3R17CrossedChildOneBits

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R17RetireInactiveBits
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Only the actual final retirement/inactivity and childfulness are
||| evaluated. The frame, not this test, supplies component and raw parent.
public export
0 l3r17CrossedChildOneBits : (side : Bool) ->
  ( l3r17RetireInactiveBits (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach side)))) = Just (True, True),
    hasChild {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach side))) = True )
l3r17CrossedChildOneBits False = (Refl, Refl)
l3r17CrossedChildOneBits True = (Refl, Refl)
