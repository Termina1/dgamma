module DGamma.CP5L3R66R16IdentityResult

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R13CrossedCanonicalCapitalObligation
import DGamma.CP5L3R14CrossedCapitalsGivenNativeInputs
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15CrossedCapitals
import DGamma.CP5L3R16CrossedIdentityInputs
import DGamma.CP5L3R19CP3Premises
import DGamma.CP5L3R19CrossedCP3Premises
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R44R16IdentityDemand
import DGamma.CP5L3R66AssembleResult
import DGamma.CP5L3R66ResultFactors
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Positive point on the very same originals as R15. R16's existing
||| identity input admits R44 demand; the R15 schedules are on the tapes
||| independently of the choice of maps. This closed harness is erased.
public export
0 l3r66R16IdentityResult :
  ConfluenceResult Nat Void Unit Void (const Unit) (DPair.fst l3r15CrossedCapitals)
    (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
    (generatedGenerationBijection (DPair.fst (l3r16CrossedIdentityInputs False True)))
    (currentNameBijection (endpointRenaming (DPair.fst (l3r16CrossedIdentityInputs False True))))
l3r66R16IdentityResult = onOriginals
  l3r19CrossedCP3Premises (DPair.fst (l3r16CrossedIdentityInputs False True))
  (canonicalSchedule (fst (DPair.snd l3r15CrossedCapitals)))
  (canonicalSchedule (snd (DPair.snd l3r15CrossedCapitals))) l3r44R16IdentityDemand
  where
    0 onOriginals :
      {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
      {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
      {initial, endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
      {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
      L3R19CP3Premises nameEq keyEq protocol tapeL tapeR ->
      (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
      CanonicalSchedule Nat Void Unit Void (const Unit) protocol nameEq keyEq tapeL ->
      CanonicalSchedule Nat Void Unit Void (const Unit) protocol nameEq keyEq tapeR ->
      L3R43PortableStaticDemand inputs ->
      ConfluenceResult Nat Void Unit Void (const Unit) protocol nameEq keyEq tapeL tapeR
        (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs))
    onOriginals {nameEq} {keyEq} {protocol} {initial} {endL} {endR} {tapeL} {tapeR} premises inputs scheduleL scheduleR demand =
      l3r66AssembleResult nameEq keyEq protocol initial endL endR tapeL tapeR
        (alignedLeft premises) (alignedRight premises) (disciplinedLeft premises) (disciplinedRight premises)
        (initialWellFormed premises) (initialEmpty premises) (quietLeft premises) (quietRight premises)
        (healthyLeft premises) (healthyRight premises) (totalLeft premises) (totalRight premises)
        (independentLeft premises) (independentRight premises) inputs (MkL3R66ResultFactors scheduleL scheduleR demand)
