module DGamma.CP5L3R15CrossedReplaySuffix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R13CrossedAcceptedReplaySuffix
import DGamma.CP5L3R13CrossedCanonicalCapitalObligation
import DGamma.CP5L3R13OriginalReplaySuffix
import DGamma.CP5L3R15CrossedCapitals
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Specialize the accepted scanner and actual identity replay, including
||| the exact bridge indices, to the two now-produced independent schedules.
||| This declaration produces only positive antecedent data.
public export
0 l3r15CrossedReplaySuffix : L3R13OriginalReplaySuffix Nat Void Unit Void (const Unit)
  (DPair.fst l3r15CrossedCapitals) (the (DecEq Nat) %search) (the (DecEq Void) %search)
  (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
  (DPair.fst (l3r12CrossedSameInputs False True))
  (fst (DPair.snd l3r15CrossedCapitals)) (snd (DPair.snd l3r15CrossedCapitals))
l3r15CrossedReplaySuffix = l3r13CrossedAcceptedReplaySuffix (DPair.fst l3r15CrossedCapitals)
  (fst (DPair.snd l3r15CrossedCapitals)) (snd (DPair.snd l3r15CrossedCapitals))
