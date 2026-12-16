module DGamma.CP5L3R14CrossedIdentityAccounting

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R13CrossedReducedOrdering
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14CrossedReductionCoverage
import DGamma.CP5L3R14CrossedSortedIdentity
import DGamma.CP5L3R14EmptySortedIdentity
import DGamma.CP5L3R14NoBirthAccountingLaws
import DGamma.CP5L3R14NoGeneratedUnderEmptyCoverage
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Produce O16 on exactly the reached reduction and its zero-move sort.
||| No extra accounting premise remains once placement is provided.
public export
0 l3r14CrossedIdentityAccounting : (side : Bool) ->
  (reduction : ClosingFreeReduction Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  (placement : CanonicalInputPlacement Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (reducedFinal reduction) [] (reducedTrace reduction) (reducedTrace reduction)) ->
  OneTraceOrchestrationAccounting Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side))) reduction
    (l3r13CrossedReducedOrdering side l3r14CrossedProtocol reduction) (l3r14CrossedSortedIdentity side reduction placement)
l3r14CrossedIdentityAccounting side reduction placement = deletionSortingOrchestrationAccountingSpike
  (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
  (DPair.fst (DPair.snd (l3r7FixtureReach side))) reduction (l3r13CrossedReducedOrdering side l3r14CrossedProtocol reduction)
  (l3r14CrossedSortedIdentity side reduction placement) (cumulativeEndpoint reduction) Refl
  (l3r14NoBirthAccountingLaws (cumulativeRegistrationAccounting reduction)
    (deletionSortingOccurrenceCorrespondence reduction (l3r14CrossedSortedIdentity side reduction placement))
    (l3r14NoGeneratedUnderEmptyCoverage (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
      (chainReplayCapital (reducedPremises reduction)) (l3r14CrossedReductionCoverage side reduction)))
