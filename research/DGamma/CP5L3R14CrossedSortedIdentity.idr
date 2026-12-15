module DGamma.CP5L3R14CrossedSortedIdentity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R13CrossedReducedOrdering
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14CrossedReductionCoverage
import DGamma.CP5L3R14EmptySortedIdentity
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Specialize finite Done to a genuine crossed reduction. Its empty order
||| and empty lifecycle coverage are derived, not additional sort premises.
public export
0 l3r14CrossedSortedIdentity : (side : Bool) ->
  (reduction : ClosingFreeReduction Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  CanonicalInputPlacement Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (reducedFinal reduction) [] (reducedTrace reduction) (reducedTrace reduction) ->
  SortedClosingFreeTrace Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (reducedTrace reduction)
    (l3r13CrossedReducedOrdering side l3r14CrossedProtocol reduction)
l3r14CrossedSortedIdentity side reduction placement = l3r14EmptySortedIdentity l3r14CrossedProtocol
  (the (DecEq Nat) %search) (the (DecEq Void) %search) (reducedTrace reduction) (chainReplayCapital (reducedPremises reduction))
  (orderedSupportLinearization (l3r13CrossedReducedOrdering side l3r14CrossedProtocol reduction))
  (l3r14CrossedReductionCoverage side reduction) placement
