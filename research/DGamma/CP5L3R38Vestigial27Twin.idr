module DGamma.CP5L3R38Vestigial27Twin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP3StatementChecks
import DGamma.CP3VestigialChecks
import DGamma.CalculusChecks
import DGamma.Section3Example
import DGamma.CP5L3R37FixedConfluenceObligation
import DGamma.CP5L3R38ApplyAt
import DGamma.CP5L3R38PremiseChainAt
import DGamma.CP5L3R38ResultAt
import DGamma.CP5L3R38VestigialResultAt
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the 27/18 witness's actual input and private dictionary indices.
||| Return the registrations and their dependent equivalence from one result.
public export
0 l3r38Vestigial27Theorem73PremiseChain :
  (0 claim : L3R37FixedConfluenceObligation Nat ToyKey ToyValue ToyRuntime String) ->
  (protocol : RegistrationProtocol ToyKey ToyValue ToyRuntime String) ->
  (0 witness : Vestigial27CorrespondenceWitness) ->
  L3R38PremiseChainAt protocol (vestigial27SameInputWitness witness)
    (L3R38VestigialResultAt (vestigial27SameInputWitness witness))
l3r38Vestigial27Theorem73PremiseChain claim protocol witness leftAligned
  rightAligned leftDiscipline rightDiscipline initialWellFormed initialEmpty
  leftQuiet rightQuiet leftSuccess rightSuccess leftTotal rightTotal
  leftIndependent rightIndependent proposed =
    case l3r38ApplyAt claim protocol (vestigial27SameInputWitness witness)
      leftAligned rightAligned leftDiscipline rightDiscipline initialWellFormed
      initialEmpty leftQuiet rightQuiet leftSuccess rightSuccess leftTotal
      rightTotal leftIndependent rightIndependent proposed of
        MkConfluenceResult _ _ registrations _ endpoints =>
          (registrations ** endpoints)
