module DGamma.CP5L3R24ResolveAcceptedA9LiveQueries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R23PairedLiveQueries
import DGamma.CP5L3R23ResolveAcceptedLiveQueries
import DGamma.CP5L3R24A9RefinePairedQueries
import DGamma.CP5L3R24PairedResidentQueries
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On the original CP3 registration correspondence enriched by the real
||| O21 A9 premise, live retained births have their exact consumed peers
||| live in the other original. The CP3-only query remains the R23 result;
||| closing-born and root queries still have their separate original arms.
public export
0 l3r24ResolveAcceptedA9LiveQueries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right) ->
  GeneratedOrchestrationMatched name key world error value nameEq left right mapping ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  L3R24PairedResidentQueries (l3r22ProjectPairedScan (generationTraceCorrespondence registrations))
l3r24ResolveAcceptedA9LiveQueries registrations a9 alignedL alignedR =
  l3r24A9RefinePairedQueries (l3r22ProjectPairedScan (generationTraceCorrespondence registrations))
    a9 alignedL alignedR (l3r23ResolveAcceptedLiveQueries registrations alignedL alignedR)
