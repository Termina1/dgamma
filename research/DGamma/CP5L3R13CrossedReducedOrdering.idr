module DGamma.CP5L3R13CrossedReducedOrdering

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
import DGamma.CP5L3R13EmptySupportOrder
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Produce capitalOrdering, conditional only on the exact candidate reduction.
public export
0 l3r13CrossedReducedOrdering : (side : Bool) ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (reduction : ClosingFreeReduction Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  SupportOrderingCapital Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search) (reducedFinal reduction)
l3r13CrossedReducedOrdering side protocol reduction =
  MkSupportOrderingCapital [] (l3r13EmptySupportOrder (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (reducedFinal reduction) (\actor => trans (sym (l3r13CrossedReductionSupport side protocol reduction actor))
      (trans (l3r13CrossedSupportMatchesActive side actor) (l3r13CrossedOriginalInactive side actor))))
