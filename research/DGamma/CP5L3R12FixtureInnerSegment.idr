module DGamma.CP5L3R12FixtureInnerSegment

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12DiscardPlan
import DGamma.CP5L3R12FixtureActivations
import DGamma.CP5L3R12FixtureCloseSites
import DGamma.CP5L3R12RawDiscardIndex
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Begin at the exact index left by the root prefix; stop just before the
||| crossed retirements. The grandchild's close site is in the remainder.
public export
0 l3r12FixtureInnerSegment : (side : Bool) ->
  L3R12DiscardPlan (the (DecEq Nat) %search) 7
    (l3r12RawDiscardIndex (the (DecEq Nat) %search) 7 0 emptyRegistrationIndex (l3r7FixtureWord side))
    (drop 7 (l3r7FixtureWord side)) 12
    (l3r12RawDiscardIndex (the (DecEq Nat) %search) 12 0 emptyRegistrationIndex (l3r7FixtureWord side))
    (drop 12 (l3r7FixtureWord side))
l3r12FixtureInnerSegment side =
  L3R12PlanSkip Refl $
  L3R12PlanDrop (MkRegistrationActivation (MkRegistrationGeneration 1 2) 7)
    (snd (snd (l3r12FixtureActivations side))) (snd (snd (l3r12FixtureCloseSites side))) $
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl L3R12PlanEnd
