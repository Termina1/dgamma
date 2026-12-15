module DGamma.CP5L3R12FixtureTailSegment

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12DiscardPlan
import DGamma.CP5L3R12RawDiscardIndex
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| All seven remaining physical edges are nonregistration actions on
||| either original, including the two different sibling-retirement orders.
public export
0 l3r12FixtureTailSegment : (side : Bool) ->
  L3R12DiscardPlan (the (DecEq Nat) %search) 12
    (l3r12RawDiscardIndex (the (DecEq Nat) %search) 12 0 emptyRegistrationIndex (l3r7FixtureWord side))
    (drop 12 (l3r7FixtureWord side)) 19
    (l3r12RawDiscardIndex (the (DecEq Nat) %search) 19 0 emptyRegistrationIndex (l3r7FixtureWord side)) []
l3r12FixtureTailSegment False =
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl L3R12PlanEnd
l3r12FixtureTailSegment True =
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl L3R12PlanEnd
