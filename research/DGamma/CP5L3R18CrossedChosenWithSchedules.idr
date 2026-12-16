module DGamma.CP5L3R18CrossedChosenWithSchedules

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R12CrossedUniqueInsertions
import DGamma.CP5L3R13CrossedAcceptedA9
import DGamma.CP5L3R13CrossedCanonicalCapitalObligation
import DGamma.CP5L3R13OriginalReplaySuffix
import DGamma.CP5L3R15CrossedCapitals
import DGamma.CP5L3R15CrossedReplaySuffix
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R18CrossedChosenEndpoint
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On the exact R15 common schedules and replay suffix, historical A9 and
||| B's exact chosen endpoint coexist. A9 still indexes the crossed history,
||| not identity history or a CP3 CurrentEndpointRenaming at the chosen map.
public export
0 l3r18CrossedChosenWithSchedules :
  ( GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
      (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
      (generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs False True))),
    UniqueRawNameInsertions Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (DPair.fst (DPair.snd (l3r7FixtureReach False))),
    UniqueRawNameInsertions Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (DPair.fst (DPair.snd (l3r7FixtureReach True))),
    L3R13OriginalReplaySuffix Nat Void Unit Void (const Unit)
      (DPair.fst l3r15CrossedCapitals) (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
      (DPair.fst (l3r12CrossedSameInputs False True))
      (fst (DPair.snd l3r15CrossedCapitals)) (snd (DPair.snd l3r15CrossedCapitals)),
    (result : L3R18ChosenEndpoint (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (DPair.fst (l3r12CrossedSameInputs False True)) ** chosen result = identityNameBijection) )
l3r18CrossedChosenWithSchedules =
  (l3r13CrossedAcceptedA9, l3r12CrossedUniqueInsertions False, l3r12CrossedUniqueInsertions True,
   l3r15CrossedReplaySuffix, l3r18CrossedChosenEndpoint)
