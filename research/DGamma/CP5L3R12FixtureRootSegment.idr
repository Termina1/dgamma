module DGamma.CP5L3R12FixtureRootSegment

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

||| Stop just before the inner Begin. Both discarded registrations have
||| closing sites strictly beyond this segment, in its genuine remainder.
public export
0 l3r12FixtureRootSegment : (side : Bool) ->
  L3R12DiscardPlan (the (DecEq Nat) %search) 0 emptyRegistrationIndex (l3r7FixtureWord side) 7
    (l3r12RawDiscardIndex (the (DecEq Nat) %search) 7 0 emptyRegistrationIndex (l3r7FixtureWord side))
    (drop 7 (l3r7FixtureWord side))
l3r12FixtureRootSegment side =
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $
  L3R12PlanDrop (MkRegistrationActivation (MkRegistrationGeneration 0 0) 1)
    (fst (l3r12FixtureActivations side)) (fst (l3r12FixtureCloseSites side)) $
  L3R12PlanSkip Refl $
  L3R12PlanDrop (MkRegistrationActivation (MkRegistrationGeneration 0 0) 1)
    (fst (snd (l3r12FixtureActivations side))) (fst (snd (l3r12FixtureCloseSites side))) $
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl L3R12PlanEnd
