module DGamma.CP5L3R24ResolveO21SameInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R24PairedResidentQueries
import DGamma.CP5L3R24ResolveAcceptedA9LiveQueries
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| O21's original same-inputs route to the bilateral result. The A9 map
||| is literally the historical map of these inputs; the current raw name
||| map and the endpoint matching fields are not used in this derivation.
public export
0 l3r24ResolveO21SameInputs :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  L3R24PairedResidentQueries
    (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))
l3r24ResolveO21SameInputs inputs a9 alignedL alignedR =
  l3r24ResolveAcceptedA9LiveQueries (generatedRegistrationTree inputs) a9 alignedL alignedR
