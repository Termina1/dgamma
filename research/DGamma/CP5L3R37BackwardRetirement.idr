module DGamma.CP5L3R37BackwardRetirement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R37BilateralControls
import DGamma.CP5L3R37FromA9Packet
import DGamma.CP5L3R37ToA9Packet
import DGamma.CP5L3R36ReadMatchedRetirePacket
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r37BackwardRetirement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {last : Nat} -> {finalLive : GenerationEnvironment name} ->
  (controls : L3R37BilateralControls nameEq tapeL tapeR mapping) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  GenerationTraceScan nameEq Z [] tapeL last finalLive ->
  (source : LocatedGeneratedOrchestration name key world error value nameEq tapeR) ->
  generatedRemoval source = False ->
  (actor : name) -> (stamp : RegistrationGeneration name) -> generationBackward mapping (generatedCurrent source) = stamp ->
  lookupCurrentGeneration @{nameEq} actor finalLive = Just stamp ->
  (finalCell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endL) = Just finalCell ->
  retired finalCell = True
l3r37BackwardRetirement {mapping} controls aligned scanned source sourceKind actor stamp image atStamp finalCell found =
  case l3r37FromA9Packet source of
    (reduced ** (sourceKindExact, sourceStampExact)) => case controlToLeft controls reduced of
      (peer ** (sameKind, sameStamp)) => case l3r37ToA9Packet peer of
        (target ** (targetKindExact, targetStampExact)) =>
          l3r36ReadMatchedRetirePacket aligned scanned actor stamp atStamp finalCell found target
            (trans targetKindExact (trans sameKind (trans sourceKindExact sourceKind)))
            (trans targetStampExact (trans (sym sameStamp)
              (trans (cong (generationBackward mapping) sourceStampExact) image)))
