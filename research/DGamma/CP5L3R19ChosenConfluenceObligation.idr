module DGamma.CP5L3R19ChosenConfluenceObligation

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R19CP3Premises
import DGamma.CP5L3R19ChosenConfluenceResult
import Decidable.Equality

%default total
%unbound_implicits off

||| Repair B at the CP3 boundary: identical input contract at this host;
||| choose the endpoint raw map late and scope both directions as in R18.
||| No inhabitant is supplied for this general obligation.
public export
L3R19ChosenConfluenceObligation : Type
L3R19ChosenConfluenceObligation =
  (nameEq : DecEq Nat) -> (keyEq : DecEq Void) ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (initial, endL, endR : SystemState Nat Void (const Unit) Unit Void) ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (0 premises : L3R19CP3Premises nameEq keyEq protocol left right) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  L3R19ChosenConfluenceResult Nat Void Unit Void (const Unit) protocol nameEq keyEq inputs
