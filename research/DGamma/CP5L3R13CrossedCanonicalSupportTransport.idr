module DGamma.CP5L3R13CrossedCanonicalSupportTransport

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R13CrossedOriginalInactive
import DGamma.CP5L3R13CrossedReducedOrdering
import DGamma.CP5L3R13CrossedSupportMatchesActive
import DGamma.CP5L3R13EmptySupportOrder
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Produce capitalSupportTransport at our capitalOrdering, indexed by the
||| exact reduction endpoint and the reduction's own registration accounting.
||| No sorting or reduction witness is manufactured here.
public export
0 l3r13CrossedCanonicalSupportTransport : (side : Bool) ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (reduction : ClosingFreeReduction Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  CanonicalSupportTransport Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (l3r7FixtureReach side)) (reducedFinal reduction) (cumulativeEndpoint reduction)
    (orderedSupportNames (l3r13CrossedReducedOrdering side protocol reduction))
l3r13CrossedCanonicalSupportTransport side protocol reduction =
  canonicalSupportTransportSpike (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach side))) (reducedTrace reduction) (cumulativeEndpoint reduction)
    (cumulativeRegistrationAccounting reduction) []
    (orderedSupportLinearization (l3r13CrossedReducedOrdering side protocol reduction))
    (l3r13EmptySupportOrder (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (l3r7FixtureReach side))
      (\actor => trans (l3r13CrossedSupportMatchesActive side actor) (l3r13CrossedOriginalInactive side actor)))
