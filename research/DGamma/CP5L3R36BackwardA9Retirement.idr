module DGamma.CP5L3R36BackwardA9Retirement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R36ReadMatchedRetirePacket
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the A9 backward function, kind law and generation law are needed
||| for this positive implication. The destination stamp must really be final.
public export
0 l3r36BackwardA9Retirement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {last : Nat} -> {finalLive : GenerationEnvironment name} ->
  (a9 : GeneratedOrchestrationMatched name key world error value nameEq tapeL tapeR mapping) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  GenerationTraceScan nameEq Z [] tapeL last finalLive ->
  (source : LocatedGeneratedOrchestration name key world error value nameEq tapeR) ->
  generatedRemoval source = False ->
  (actor : name) -> (stamp : RegistrationGeneration name) -> generationBackward mapping (generatedCurrent source) = stamp ->
  lookupCurrentGeneration @{nameEq} actor finalLive = Just stamp ->
  (finalCell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endL) = Just finalCell ->
  retired finalCell = True
l3r36BackwardA9Retirement a9 aligned scanned source sourceKind actor stamp image atStamp finalCell found =
  l3r36ReadMatchedRetirePacket aligned scanned actor stamp atStamp finalCell found (generatedBackward a9 source)
    (trans (generatedBackwardKind a9 source) sourceKind) (trans (sym (generatedBackwardGeneration a9 source)) image)
