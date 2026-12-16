module DGamma.CP5L3R28RightInactiveReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R16InactiveControlView
import DGamma.CP5L3R28RightReach
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| All-name finite readback on the new right endpoint. Both presence
||| and absence are observed from its actual registry, not a model table.
public export
0 l3r28RightInactiveReadback : (actor : Nat) ->
  l3r16InactiveControlView
    (lookupFiber @{the (DecEq Nat) %search} actor (registry (DPair.fst l3r28RightReach))) =
  (case actor of
    Z => Just (l3r7FixtureComponent 0, Root, True, True)
    S (S Z) => Just (l3r7FixtureComponent 2, ChildOf 0, True, True)
    _ => Nothing)
l3r28RightInactiveReadback Z = Refl
l3r28RightInactiveReadback (S Z) = Refl
l3r28RightInactiveReadback (S (S Z)) = Refl
l3r28RightInactiveReadback (S (S (S _))) = Refl
