module DGamma.CP5L3R18ChosenEndpointObligation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5L3R13OriginalReplaySuffix
import DGamma.CP5L3R18ChosenEndpoint
import Decidable.Equality

%default total
%unbound_implicits off

||| Repair B, research only. Keep the original O21 history and replay
||| arguments (the suffix is packaged as in R13). Return the current raw
||| bijection instead of fixing it before comparison. This Type is open;
||| no general selector or inhabitant is claimed, and the original O21
||| obligation remains separate and unchanged.
public export
L3R18ChosenEndpointObligation : Type
L3R18ChosenEndpointObligation =
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (capitalL : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (capitalR : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 history : GeneratedOrchestrationMatched name key world error value nameEq
    left right (generatedGenerationBijection inputs)) ->
  (0 suffix : L3R13OriginalReplaySuffix name key world error value protocol nameEq keyEq
    left right inputs capitalL capitalR) ->
  L3R18ChosenEndpoint nameEq keyEq inputs
