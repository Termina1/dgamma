module DGamma.CP5L3R13CrossedAcceptedReplaySuffix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R13CrossedReplaySuffix
import DGamma.CP5L3R13OriginalReplaySuffix
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The open inputs for this diagnostic remain a common protocol and two
||| *actual* independent canonical capitals. No premise after A9 remains
||| a separate producer obligation once these capitals are available.
public export
0 l3r13CrossedAcceptedReplaySuffix :
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (leftCapital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach False)))) ->
  (rightCapital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach True)))) ->
  L3R13OriginalReplaySuffix Nat Void Unit Void (const Unit) protocol (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
    (DPair.fst (l3r12CrossedSameInputs False True)) leftCapital rightCapital
l3r13CrossedAcceptedReplaySuffix protocol leftCapital rightCapital =
  l3r13CrossedReplaySuffix False True protocol (DPair.fst (l3r12CrossedSameInputs False True)) leftCapital rightCapital
