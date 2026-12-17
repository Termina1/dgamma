module DGamma.R248GeneratedCurrentActor

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A9 cannot use a different raw actor while retaining the same scanned
||| stamp. The law comes from the packet's own native current-birth proof.
public export
0 r248GeneratedCurrentActor :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq tape) ->
  generationName (generatedCurrent packet) = generatedActor packet
r248GeneratedCurrentActor {name} {key} {world} {error} {value} {nameEq} packet =
  cong generationName (currentBirthStampExact (currentBirthFromGenerationScan name key world error value nameEq
    (beforeActionOccurrence (generatedOccurrence packet)) (generatedScanOrdinal packet) (generatedLive packet)
    (generatedScan packet) (generatedActor packet) (generatedCurrent packet) (generatedCurrentExact packet)))
