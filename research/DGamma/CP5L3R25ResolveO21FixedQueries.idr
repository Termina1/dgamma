module DGamma.CP5L3R25ResolveO21FixedQueries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R24ResolveO21SameInputs
import DGamma.CP5L3R25AttachFixedCoordinates
import DGamma.CP5L3R25FixedRetainedQueries
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Both retained coordinates on the actual O21 input scan, with the
||| historical A9 witness and the original current endpoint witness used
||| for different purposes. This is not a CP3-only query upgrade.
public export
0 l3r25ResolveO21FixedQueries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  L3R25FixedRetainedQueries (currentNameBijection (endpointRenaming inputs))
    (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))
l3r25ResolveO21FixedQueries inputs a9 alignedL alignedR =
  l3r25AttachFixedCoordinates (endpointRenaming inputs)
    (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))
    (l3r24ResolveO21SameInputs inputs a9 alignedL alignedR)
