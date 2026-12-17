module DGamma.CP5L3R33ApplyLengthCandidate

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R19CP3Premises
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R32BirthLengthAt
import DGamma.CP5L3R32BirthLengthDemand
import DGamma.CP5L3R32FixedBirthLengths
import DGamma.CP5L3R32LengthConfluenceObligation
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33ActualPremises
import DGamma.CP5L3R33LengthAdmission
import DGamma.CP5L3R33RetiredFork
import DGamma.Metatheory
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Fully apply a hypothetical R32 A05 to this one admissible input, retaining
||| the exact produced result. Only the certified identities of the two supplied
||| maps are used to index it; no A9 or result field is assumed as a premise.
public export
0 l3r33ApplyLengthCandidate : L3R32LengthConfluenceObligation Nat Void (const Unit) Unit Void ->
  ConfluenceResult Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r21RetainedReach True))) (rightTape l3r33ActualFork)
    identityRegistrationGenerationBijection identityNameBijection
l3r33ApplyLengthCandidate candidate = case l3r33LengthAdmission of
  (inputs ** (historyId, rawId, lengths)) => apply l3r14CrossedProtocol l3r33ActualPremises inputs historyId rawId lengths
  where
    0 apply : {initial, endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
      {left : Transitions initial endL} -> {right : Transitions initial endR} ->
      (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
      L3R19CP3Premises (the (DecEq Nat) %search) (the (DecEq Void) %search) protocol left right ->
      (input : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search) left right) ->
      generatedGenerationBijection input = identityRegistrationGenerationBijection ->
      currentNameBijection (endpointRenaming input) = identityNameBijection ->
      L3R32FixedBirthLengths input ->
      ConfluenceResult Nat Void Unit Void (const Unit) protocol (the (DecEq Nat) %search) (the (DecEq Void) %search)
        left right identityRegistrationGenerationBijection identityNameBijection
    apply {initial} {endL} {endR} {left} {right} protocol premises input historyId rawId lengths =
      replace {p = \raw => ConfluenceResult Nat Void Unit Void (const Unit) protocol (the (DecEq Nat) %search)
        (the (DecEq Void) %search) left right identityRegistrationGenerationBijection raw} rawId
        (replace {p = \history => ConfluenceResult Nat Void Unit Void (const Unit) protocol (the (DecEq Nat) %search)
          (the (DecEq Void) %search) left right history (currentNameBijection (endpointRenaming input))} historyId
          (candidate (the (DecEq Nat) %search) (the (DecEq Void) %search)
            protocol initial endL endR left right (alignedLeft premises) (alignedRight premises)
            (disciplinedLeft premises) (disciplinedRight premises) (initialWellFormed premises) (initialEmpty premises)
            (quietLeft premises) (quietRight premises) (healthyLeft premises) (healthyRight premises)
            (totalLeft premises) (totalRight premises) (independentLeft premises) (independentRight premises) input lengths))
