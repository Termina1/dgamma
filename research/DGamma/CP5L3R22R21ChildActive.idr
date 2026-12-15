module DGamma.CP5L3R22R21ChildActive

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

||| Only a Boolean lifecycle observation on the demanded child of each real
||| original. This is not a full-fiber equality or a bilateral control proof.
public export
0 l3r22R21ChildActive : (side : Bool) ->
  map (\fiber => isActive (fiberLifecycle fiber))
    (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} (if side then 2 else 1) (registry (DPair.fst (l3r21RetainedReach side)))) = Just True
l3r22R21ChildActive False = Refl
l3r22R21ChildActive True = Refl
