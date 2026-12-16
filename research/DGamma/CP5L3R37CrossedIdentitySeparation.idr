module DGamma.CP5L3R37CrossedIdentitySeparation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R16CrossedIdentityA9Rejected
import DGamma.CP5L3R16CrossedIdentityInputs
import DGamma.CP5L3R18CrossedFixedIdentityControl
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R37BirthsFromR18
import DGamma.CP5L3R37CrossedIdentityControls
import DGamma.CP5L3R37ProposedInput
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The existing R7 pair at the R16 identity input separates the candidate
||| from full ordered A9. No claim of paper same-orchestration on this pair.
public export
0 l3r37CrossedIdentitySeparation :
  (L3R37ProposedInput (DPair.fst (l3r16CrossedIdentityInputs False True)),
   Not (GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
     (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
     (generatedGenerationBijection (DPair.fst (l3r16CrossedIdentityInputs False True)))))
l3r37CrossedIdentitySeparation =
  (MkL3R37ProposedInput (l3r37BirthsFromR18 (fst l3r18CrossedFixedIdentityControl)) l3r37CrossedIdentityControls,
   l3r16CrossedIdentityA9Rejected (fst (DPair.snd (l3r16CrossedIdentityInputs False True))))
