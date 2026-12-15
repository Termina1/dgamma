module DGamma.CP5L3R19FixedIdentityControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R16CrossedIdentityInputs
import DGamma.CP5L3R18CrossedFixedIdentityControl
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R19CP3Premises
import DGamma.CP5L3R19CrossedCP3Premises
import DGamma.CP5L3R19FixedCrossedLegacy
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| All A's CP3 antecedents and the resulting fixed-index result coexist.
||| The same-inputs witness is the actual R16 identity-history witness at
||| the indicated indices. This is intentionally not an A9 control.
public export
0 l3r19FixedIdentityControl :
  ( L3R19CP3Premises (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
      (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True))),
    L3R18FixedBirthEvidence l3r14CrossedProtocol (DPair.fst (l3r16CrossedIdentityInputs False True)),
    ConfluenceResult Nat Void Unit Void (const Unit) l3r14CrossedProtocol
      (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
      (generatedGenerationBijection (DPair.fst (l3r16CrossedIdentityInputs False True)))
      (currentNameBijection (endpointRenaming (DPair.fst (l3r16CrossedIdentityInputs False True)))) )
l3r19FixedIdentityControl = case l3r18CrossedFixedIdentityControl of
  (births, _) => (l3r19CrossedCP3Premises, births, l3r19FixedCrossedLegacy l3r19CrossedCP3Premises births)
