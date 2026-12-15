module DGamma.CP5L3R22R21DemandedCell

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21FinalGuards
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R22ActiveCell
import DGamma.CP5L3R22ObserveActiveCell
import DGamma.CP5L3R22R21ChildActive
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Inspect just the one demanded child row on the requested side. Existing
||| literal component, parent and retirement readbacks, plus the real Active
||| observation, fix the indices of its faithful native lookup packet.
public export
0 l3r22R21DemandedCell : (side : Bool) ->
  L3R22ActiveCell (the (DecEq Nat) %search) (if side then 2 else 1) (l3r7FixtureComponent 3) (ChildOf 0)
    (DPair.fst (l3r21RetainedReach side))
l3r22R21DemandedCell side = observe
  (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} (if side then 2 else 1) (registry (DPair.fst (l3r21RetainedReach side)))) Refl
  where
    0 observe : (seen : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
      lookupFiber @{the (DecEq Nat) %search} (if side then 2 else 1) (registry (DPair.fst (l3r21RetainedReach side))) = seen ->
      L3R22ActiveCell (the (DecEq Nat) %search) (if side then 2 else 1) (l3r7FixtureComponent 3) (ChildOf 0)
        (DPair.fst (l3r21RetainedReach side))
    observe seen exact = l3r22ObserveActiveCell (the (DecEq Nat) %search) (if side then 2 else 1)
      (DPair.fst (l3r21RetainedReach side)) (l3r7FixtureComponent 3) (ChildOf 0) seen exact
      (replace {p = \cell => map (\fiber => isActive (fiberLifecycle fiber)) cell = Just True} exact (l3r22R21ChildActive side))
      (replace {p = \cell => map (\fiber => (fiberParent fiber, retired fiber, fiberComponent fiber)) cell =
        Just (ChildOf 0, False, l3r7FixtureComponent 3)} exact (snd (snd (snd (l3r21FinalGuards side)))))
