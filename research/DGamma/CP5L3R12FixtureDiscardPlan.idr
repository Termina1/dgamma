module DGamma.CP5L3R12FixtureDiscardPlan

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12ComposeDiscardPlan
import DGamma.CP5L3R12DiscardPlan
import DGamma.CP5L3R12FixtureInnerSegment
import DGamma.CP5L3R12FixtureRootSegment
import DGamma.CP5L3R12FixtureTailSegment
import DGamma.CP5L3R12RawDiscardIndex
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Fully generated on the raw word, with the two live-activation cuts and
||| every discarded birth resolved before interpreting any dependent tape.
public export
0 l3r12FixtureDiscardPlan : (side : Bool) ->
  L3R12DiscardPlan (the (DecEq Nat) %search) 0 emptyRegistrationIndex (l3r7FixtureWord side) 19
    (l3r12RawDiscardIndex (the (DecEq Nat) %search) 19 0 emptyRegistrationIndex (l3r7FixtureWord side)) []
l3r12FixtureDiscardPlan side =
  l3r12ComposeDiscardPlan (l3r12FixtureRootSegment side)
    (l3r12ComposeDiscardPlan (l3r12FixtureInnerSegment side) (l3r12FixtureTailSegment side))
