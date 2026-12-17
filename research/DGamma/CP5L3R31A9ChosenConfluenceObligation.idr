module DGamma.CP5L3R31A9ChosenConfluenceObligation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R19CP3Premises
import DGamma.CP5L3R19ChosenConfluenceResult
import Decidable.Equality

%default total
%unbound_implicits off

||| Research-only refinement of the R19 chosen obligation at the same host.
||| Preserve all R19 premises, the exact supplied CP3 inputs and the exact
||| old R19 chosen result. Only add actual A9 at the supplied history; do not
||| demand coupling at the chosen raw map. No general inhabitant is supplied.
public export
L3R31A9ChosenConfluenceObligation : Type
L3R31A9ChosenConfluenceObligation =
  (nameEq : DecEq Nat) -> (keyEq : DecEq Void) ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (initial, endL, endR : SystemState Nat Void (const Unit) Unit Void) ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (0 premises : L3R19CP3Premises nameEq keyEq protocol left right) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (0 actualA9 : GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) nameEq
    left right (generatedGenerationBijection inputs)) ->
  L3R19ChosenConfluenceResult Nat Void Unit Void (const Unit) protocol nameEq keyEq inputs
