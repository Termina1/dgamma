module DGamma.CP5L3R38FreshChoiceTwin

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

||| Both private dictionaries, the initial/final states and the original
||| named tapes come from blockerPairSameInputs. The public yield observation
||| supplies the exact private protocol index separately.
public export
0 l3r38FreshChoiceTheorem73PremiseChain :
  (0 claim : L3R37FixedConfluenceObligation Nat RegistrationTestKey RegistrationTestValue Unit String) ->
  (0 witness : FreshChoiceCorrespondenceWitness) ->
  L3R38PremiseChainAt (l3r38ProtocolAtYield positiveParentRegistrationYield)
    (blockerPairSameInputs witness)
    (L3R38ResultAt (l3r38ProtocolAtYield positiveParentRegistrationYield)
      (blockerPairSameInputs witness))
l3r38FreshChoiceTheorem73PremiseChain claim witness =
  l3r38ApplyAt claim (l3r38ProtocolAtYield positiveParentRegistrationYield)
    (blockerPairSameInputs witness)
