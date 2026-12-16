module DGamma.CP5L3R38CrossParentPermutationTwin

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP3StatementChecks
import DGamma.CP5L3R37FixedConfluenceObligation
import DGamma.CP5L3R38ApplyAt
import DGamma.CP5L3R38PremiseChainAt
import DGamma.CP5L3R38ProtocolAtYield
import DGamma.CP5L3R38ResultAt
import Decidable.Equality

%default total
%unbound_implicits off

||| Specialize to the cross-parent fixture's own input, including its original
||| permutation of historical births rather than the fresh-choice fixture.
public export
0 l3r38CrossParentPermutationTheorem73PremiseChain :
  (0 claim : L3R37FixedConfluenceObligation Nat RegistrationTestKey RegistrationTestValue Unit String) ->
  (0 witness : CrossParentPermutationCorrespondenceWitness) ->
  L3R38PremiseChainAt (l3r38ProtocolAtYield positiveParentRegistrationYield)
    (crossParentBlockerSameInputs witness)
    (L3R38ResultAt (l3r38ProtocolAtYield positiveParentRegistrationYield)
      (crossParentBlockerSameInputs witness))
l3r38CrossParentPermutationTheorem73PremiseChain claim witness =
  l3r38ApplyAt claim (l3r38ProtocolAtYield positiveParentRegistrationYield)
    (crossParentBlockerSameInputs witness)
