module DGamma.CP5L3R66R15ReplayCriterionNegative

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
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R12CrossedUniqueInsertions
import DGamma.CP5L3R13CrossedAcceptedA9
import DGamma.CP5L3R13CrossedCanonicalCapitalObligation
import DGamma.CP5L3R13OriginalReplaySuffix
import DGamma.CP5L3R15CrossedCapitals
import DGamma.CP5L3R15CrossedReplaySuffix
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R44RejectR16Crossed
import DGamma.CP5L3R66AdmittedReplayCriterion
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The specific old R15 replay datum is admitted but its endpoint target
||| fails the exact criterion. R44 rules out demand at the original crossed
||| maps by unequal literal birth payloads. No alternative map is excluded.
public export
0 l3r66R15ReplayCriterionNegative : Not
  (SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True)))
    (currentNameBijection (endpointRenaming (DPair.fst (l3r12CrossedSameInputs False True)))))
l3r66R15ReplayCriterionNegative = rejectAt
  (DPair.fst (l3r12CrossedSameInputs False True)) l3r44RejectR16Crossed
  (l3r66AdmittedReplayCriterion {name = Nat} {key = Void} {world = Unit} {error = Void} {value = const Unit}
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
  where
    0 rejectAt :
      {initial, endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
      {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
      (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search) tapeL tapeR) ->
      Not (L3R43PortableStaticDemand inputs) ->
      ( SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
          (the (DecEq Nat) %search) (the (DecEq Void) %search)
          (generatedRegistrationTree inputs) (currentNameBijection (endpointRenaming inputs)) ->
          L3R43PortableStaticDemand inputs
      , L3R43PortableStaticDemand inputs ->
          SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
            (the (DecEq Nat) %search) (the (DecEq Void) %search)
            (generatedRegistrationTree inputs) (currentNameBijection (endpointRenaming inputs)) ) ->
      Not (SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
        (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (generatedRegistrationTree inputs) (currentNameBijection (endpointRenaming inputs)))
    rejectAt inputs noDemand (necessary, _) endpoint = noDemand (necessary endpoint)
