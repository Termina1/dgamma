module DGamma.CP5L3R16CrossedResidentClosingGap

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureEndpoints
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R15ChildOneCursor
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R16ClosedCannotSurvive
import DGamma.CP5L3R16CrossedOneClosed
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On each original the exact birth cannot enter CP3's survivor matching,
||| but it still has a resident component and child. Simply requiring
||| survivor matches for the missing row would exclude this authentic trace.
public export
0 l3r16CrossedResidentClosingGap : (side : Bool) ->
  ( Not (SurvivingRegistration (registrationEventAt @{the (DecEq Nat) %search} 2
      (l3r12RawDiscardIndex (the (DecEq Nat) %search) 2 0 emptyRegistrationIndex (l3r7FixtureWord side))
      1 0 (l3r7FixtureComponent 1)) (cutTape (l3r15PopCursor (l3r15ChildOneCursor side)))),
    map (fiberComponent {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void})
      (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach side)))) = Just (l3r7FixtureComponent 1),
    hasChild {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach side))) = True)
l3r16CrossedResidentClosingGap side = case l3r7FixtureEndpoints side of
  (_, _, _, child, _, component, _, _) => (l3r16ClosedCannotSurvive (l3r16CrossedOneClosed side), component, child)
