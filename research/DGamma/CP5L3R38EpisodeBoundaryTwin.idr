module DGamma.CP5L3R38EpisodeBoundaryTwin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CalculusChecks
import DGamma.CP3StatementChecks
import DGamma.Section3Example
import DGamma.CP5L3R37FixedConfluenceObligation
import DGamma.CP5L3R38ApplyAt
import DGamma.CP5L3R38PremiseChainAt
import DGamma.CP5L3R38ResultAt
import Decidable.Equality

%default total
%unbound_implicits off

||| Conditional twin of the original episode-boundary check. Its original
||| finals are inferred from the same-input field, including private projections.
public export
0 l3r38EpisodeBoundaryTheorem73PremiseChain :
  (0 claim : L3R37FixedConfluenceObligation Nat ToyKey ToyValue ToyRuntime String) ->
  (protocol : RegistrationProtocol ToyKey ToyValue ToyRuntime String) ->
  (0 witness : EpisodeBoundaryCorrespondenceWitness) ->
  L3R38PremiseChainAt protocol (episodeBoundarySameInputWitness witness)
    (L3R38ResultAt protocol (episodeBoundarySameInputWitness witness))
l3r38EpisodeBoundaryTheorem73PremiseChain claim protocol witness =
  l3r38ApplyAt claim protocol (episodeBoundarySameInputWitness witness)
