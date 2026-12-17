module DGamma.CP5L3R16CrossedAcceptedIdentityEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R16CrossedEndpointIdentity
import DGamma.CP5L3R16CrossedIdentityInputs
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Produce the exact positive endpoint field at the alternate inputs'
||| own tree and own current map, not just at a separately proposed map.
public export
0 l3r16CrossedAcceptedIdentityEndpoint : (sideL, sideR : Bool) ->
  SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (generatedRegistrationTree (DPair.fst (l3r16CrossedIdentityInputs sideL sideR)))
    (currentNameBijection (endpointRenaming (DPair.fst (l3r16CrossedIdentityInputs sideL sideR))))
l3r16CrossedAcceptedIdentityEndpoint sideL sideR = observed (l3r16CrossedIdentityInputs sideL sideR)
  where
    0 observed :
      (seen : (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) **
        (generatedGenerationBijection inputs = identityRegistrationGenerationBijection,
         currentNameBijection (endpointRenaming inputs) = identityNameBijection))) ->
      SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
        (the (DecEq Nat) %search) (the (DecEq Void) %search) (generatedRegistrationTree (DPair.fst seen))
        (currentNameBijection (endpointRenaming (DPair.fst seen)))
    observed (inputs ** (_, fixed)) = replace {p = SystemEquivalentByRenamingModuloVestigial
      Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (generatedRegistrationTree inputs)} (sym fixed)
      (l3r16CrossedEndpointIdentity sideL sideR (generatedRegistrationTree inputs))
