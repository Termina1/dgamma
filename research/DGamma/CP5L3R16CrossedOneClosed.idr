module DGamma.CP5L3R16CrossedOneClosed

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R12CloseFromSite
import DGamma.CP5L3R12FixtureActivations
import DGamma.CP5L3R12FixtureCloseSites
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R15ChildOneCursor
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Child 1@2 is a closing-episode birth. Read the actual LUnload 0 in the
||| suffix *after that Insert*, not the terminal state or a projected tape.
public export
0 l3r16CrossedOneClosed : (side : Bool) ->
  DeletedClosingRegistration (registrationEventAt @{the (DecEq Nat) %search} 2
    (l3r12RawDiscardIndex (the (DecEq Nat) %search) 2 0 emptyRegistrationIndex (l3r7FixtureWord side))
    1 0 (l3r7FixtureComponent 1)) (cutTape (l3r15PopCursor (l3r15ChildOneCursor side)))
l3r16CrossedOneClosed side = l3r12CloseFromSite {ordinal = 2} {child = 1} {parent = 0} {site = 15}
  (l3r12RawDiscardIndex (the (DecEq Nat) %search) 2 0 emptyRegistrationIndex (l3r7FixtureWord side))
  (MkRegistrationActivation (MkRegistrationGeneration 0 0) 1) (fst (l3r12FixtureActivations side))
  (cutWord (l3r15PopCursor (l3r15ChildOneCursor side))) (fst (l3r12FixtureCloseSites side))
