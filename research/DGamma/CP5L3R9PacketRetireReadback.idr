module DGamma.CP5L3R9PacketRetireReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5GeneratedRetirementTransportSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back a retirement at the packet's own physical index, using the
||| raw name of its authenticated generation, not a supplied actor guess.
export
0 l3r9PacketRetireReadback :
  {name, key, world, error : Type} -> {value : key -> Type} -> (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq tape) ->
  (0 isRetire : generatedRemoval packet = False) ->
  rawClosingActionAt name key world error value (locatedActionOrdinal (generatedOccurrence packet)) tape =
    Just (ORetire (generationName (generatedCurrent packet)))
l3r9PacketRetireReadback {name} {key} {world} {error} {value} nameEq tape packet isRetire =
  trans (rawClosingActionAtLocated name key world error value tape
    (generatedOrchestrationAction name key world error value (generatedRemoval packet) (generatedActor packet))
    (generatedOccurrence packet))
    (trans (cong (\kind => Just (generatedOrchestrationAction name key world error value kind (generatedActor packet))) isRetire)
      (cong (\actor => Just (ORetire actor)) (sym (cong generationName
        (currentBirthStampExact (generatedPacketCurrentBirth name key world error value nameEq tape packet))))))
