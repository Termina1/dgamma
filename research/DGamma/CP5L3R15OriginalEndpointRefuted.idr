module DGamma.CP5L3R15OriginalEndpointRefuted

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7OriginalEndpointObligation
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedAcceptedTargetRejected
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R12CrossedUniqueInsertions
import DGamma.CP5L3R13CrossedAcceptedA9
import DGamma.CP5L3R13CrossedCanonicalCapitalObligation
import DGamma.CP5L3R13OriginalReplaySuffix
import DGamma.CP5L3R15CrossedCapitals
import DGamma.CP5L3R15CrossedReplaySuffix
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Refute the exact universally quantified research helper by one legitimate
||| choice of its inputs and the map already fixed by those inputs. The
||| argument is hypothetical: this proof does not invoke the frozen helper.
||| No conclusion is drawn about existence of a different endpoint bijection.
public export
0 l3r15OriginalEndpointRefuted : Not L3R7OriginalEndpointObligation
l3r15OriginalEndpointRefuted proposed = l3r12CrossedAcceptedTargetRejected False True
  (proposed {name = Nat} {key = Void} {world = Unit} {error = Void} {value = const Unit}
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst l3r15CrossedCapitals)
    {initial = MkSystemState () emptyContext}
    {leftFinal = DPair.fst (l3r7FixtureReach False)} {rightFinal = DPair.fst (l3r7FixtureReach True)}
    {replayedLeftFinal = originalReplayedFinal l3r15CrossedReplaySuffix}
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
    (DPair.fst (l3r12CrossedSameInputs False True))
    (fst (DPair.snd l3r15CrossedCapitals)) (snd (DPair.snd l3r15CrossedCapitals))
    (l3r12CrossedUniqueInsertions False) (l3r12CrossedUniqueInsertions True) l3r13CrossedAcceptedA9
    (scannerCapital l3r15CrossedReplaySuffix) (originalReplayedTape l3r15CrossedReplaySuffix)
    (originalReplayRelation l3r15CrossedReplaySuffix) (originalReplayEndpoint l3r15CrossedReplaySuffix)
    (originalReplayOccurrences l3r15CrossedReplaySuffix) (originalReplayBridge l3r15CrossedReplaySuffix))
