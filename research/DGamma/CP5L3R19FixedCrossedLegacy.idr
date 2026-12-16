module DGamma.CP5L3R19FixedCrossedLegacy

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
import DGamma.CP5L3R15CrossedNativeInputs
import DGamma.CP5L3R16CrossedAcceptedIdentityEndpoint
import DGamma.CP5L3R16CrossedIdentityInputs
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R19CP3Premises
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Restricted body of A, only at the two real crossed tapes and the R16
||| identity input. Schedules are the two R15 producer projections. The
||| endpoint proof is independently checked on these tapes, not derived
||| from an abstract birth-premise oracle.
public export
0 l3r19FixedCrossedLegacy :
  (0 premises : L3R19CP3Premises (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))) ->
  (0 births : L3R18FixedBirthEvidence l3r14CrossedProtocol (DPair.fst (l3r16CrossedIdentityInputs False True))) ->
  ConfluenceResult Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
    (generatedGenerationBijection (DPair.fst (l3r16CrossedIdentityInputs False True)))
    (currentNameBijection (endpointRenaming (DPair.fst (l3r16CrossedIdentityInputs False True))))
l3r19FixedCrossedLegacy _ _ = MkConfluenceResult
  (capitalCanonicalSchedule (fst (DPair.snd l3r15CrossedCapitals)))
  (capitalCanonicalSchedule (snd (DPair.snd l3r15CrossedCapitals)))
  (generatedRegistrationTree (DPair.fst (l3r16CrossedIdentityInputs False True)))
  (endpointRenaming (DPair.fst (l3r16CrossedIdentityInputs False True)))
  (l3r16CrossedAcceptedIdentityEndpoint False True)
