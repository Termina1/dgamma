module DGamma.CP5L3R18CrossedFixedIdentityControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R16CrossedAcceptedIdentityEndpoint
import DGamma.CP5L3R16CrossedIdentityInputs
import DGamma.CP5L3R18CrossedIdentityBirthEvidence
import DGamma.CP5L3R18FixedBirthEvidence
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The new fixed birth premise and exact whole endpoint control coexist at
||| the real identity input. This combines two independently obtained facts;
||| it does not prove that the birth premise alone implies this endpoint.
public export
0 l3r18CrossedFixedIdentityControl :
  ( L3R18FixedBirthEvidence l3r14CrossedProtocol (DPair.fst (l3r16CrossedIdentityInputs False True)),
    SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
      (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (generatedRegistrationTree (DPair.fst (l3r16CrossedIdentityInputs False True)))
      (currentNameBijection (endpointRenaming (DPair.fst (l3r16CrossedIdentityInputs False True)))) )
l3r18CrossedFixedIdentityControl =
  (l3r18CrossedIdentityBirthEvidence False True, l3r16CrossedAcceptedIdentityEndpoint False True)
