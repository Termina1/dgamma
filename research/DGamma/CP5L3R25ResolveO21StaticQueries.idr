module DGamma.CP5L3R25ResolveO21StaticQueries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R25AttachStaticProvenance
import DGamma.CP5L3R25ResolveO21FixedQueries
import DGamma.CP5L3R25StaticRetainedQueries
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On the original O21 history and current map, return the actual final
||| retained controls' static provenance in either direction. A9 is still
||| needed to eliminate a peer removal; no chosen-map result is assumed.
public export
0 l3r25ResolveO21StaticQueries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  L3R25StaticRetainedQueries (currentNameBijection (endpointRenaming inputs))
    (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))
l3r25ResolveO21StaticQueries inputs a9 alignedL alignedR =
  l3r25AttachStaticProvenance (endpointRenaming inputs)
    (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))
    alignedL alignedR (l3r25ResolveO21FixedQueries inputs a9 alignedL alignedR)
