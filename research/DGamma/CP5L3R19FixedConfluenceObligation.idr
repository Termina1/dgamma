module DGamma.CP5L3R19FixedConfluenceObligation

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R19CP3Premises
import Decidable.Equality

%default total
%unbound_implicits off

||| Repair A at the CP3 boundary: keep its precise result type and fixed
||| indices; add bilateral stamped birth coverage. A9 remains an O21 input,
||| not a new requirement for CP3. Neither this type nor the original CP3
||| candidate is inhabited by the restricted control.
public export
L3R19FixedConfluenceObligation : Type
L3R19FixedConfluenceObligation =
  (nameEq : DecEq Nat) -> (keyEq : DecEq Void) ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (initial, endL, endR : SystemState Nat Void (const Unit) Unit Void) ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (0 premises : L3R19CP3Premises nameEq keyEq protocol left right) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (0 births : L3R18FixedBirthEvidence protocol inputs) ->
  ConfluenceResult Nat Void Unit Void (const Unit) protocol nameEq keyEq left right
    (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs))
