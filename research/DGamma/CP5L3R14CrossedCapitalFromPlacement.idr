module DGamma.CP5L3R14CrossedCapitalFromPlacement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R13CrossedCanonicalSupportTransport
import DGamma.CP5L3R13CrossedReducedOrdering
import DGamma.CP5L3R14CrossedIdentityAccounting
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14CrossedSortedIdentity
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Seal genuine independent canonical capital from actual producer indices,
||| without assuming a sorted trace or canonical accounting. This does not
||| supply the original premises, authentic reduction, or its placement.
public export
0 l3r14CrossedCapitalFromPlacement : (side : Bool) ->
  CanonicalizationPremises Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side))) ->
  (reduction : ClosingFreeReduction Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  CanonicalInputPlacement Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (reducedFinal reduction) [] (reducedTrace reduction) (reducedTrace reduction) ->
  IndependentCanonicalSchedule Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))
l3r14CrossedCapitalFromPlacement side premises reduction placement = independentCanonicalScheduleSpike
  (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
  (DPair.fst (DPair.snd (l3r7FixtureReach side))) premises reduction
  (l3r13CrossedReducedOrdering side l3r14CrossedProtocol reduction) (l3r14CrossedSortedIdentity side reduction placement)
  (l3r13CrossedCanonicalSupportTransport side l3r14CrossedProtocol reduction)
  (l3r14CrossedIdentityAccounting side reduction placement)
