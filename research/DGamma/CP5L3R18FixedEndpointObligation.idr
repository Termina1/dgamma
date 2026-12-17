module DGamma.CP5L3R18FixedEndpointObligation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5L3R13OriginalReplaySuffix
import DGamma.CP5L3R18FixedBirthEvidence
import Decidable.Equality

%default total
%unbound_implicits off

||| Repair A, research only. This is the fixed-map O21 telescope specialized
||| to R17's host, with the original replay arguments packaged as in R13 and
||| bilateral native birth coverage added. The exact output indexing stays.
||| No inhabitant is claimed, and phase/retirement, raw parent-map transport
||| and effects are still to prove. The original unconditional obligation
||| remains named in CP5L3R7OriginalEndpointObligation, not replaced here.
public export
L3R18FixedEndpointObligation : Type
L3R18FixedEndpointObligation =
  (nameEq : DecEq Nat) -> (keyEq : DecEq Void) ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  {initial, endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (capitalL : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol nameEq keyEq left) ->
  (capitalR : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol nameEq keyEq right) ->
  (0 uniqueL : UniqueRawNameInsertions Nat Void Unit Void (const Unit) nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions Nat Void Unit Void (const Unit) nameEq keyEq right) ->
  (0 history : GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) nameEq
    left right (generatedGenerationBijection inputs)) ->
  (0 suffix : L3R13OriginalReplaySuffix Nat Void Unit Void (const Unit) protocol nameEq keyEq
    left right inputs capitalL capitalR) ->
  (0 births : L3R18FixedBirthEvidence protocol inputs) ->
  SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit) nameEq keyEq
    (generatedRegistrationTree inputs) (currentNameBijection (endpointRenaming inputs))
