module DGamma.CP5L3R14CrossedReductionCoverage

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
import DGamma.CP5L3R13CrossedReductionSupport
import DGamma.CP5L3R13CrossedSupportMatchesActive
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14EmptyLifecycleCoverage
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On a genuine reduction of either original there are no lifecycle edges.
||| Transport support truth and use that reduction's exact closing-free shape.
public export
0 l3r14CrossedReductionCoverage : (side : Bool) ->
  (reduction : ClosingFreeReduction Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  LifecycleActorsCovered [] (reducedTrace reduction)
l3r14CrossedReductionCoverage side reduction = l3r14EmptyLifecycleCoverage (reducedTrace reduction)
  (\actor => unsupportedTakesNoLifecycle
    (closingFreeTraceShapeSpike (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
      (reducedTrace reduction) (reducedClosingFree reduction) (chainReplayCapital (reducedPremises reduction)))
    actor (trans (sym (l3r13CrossedReductionSupport side l3r14CrossedProtocol reduction actor))
      (trans (l3r13CrossedSupportMatchesActive side actor) (l3r13CrossedOriginalInactive side actor))))
