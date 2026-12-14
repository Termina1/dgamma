module DGamma.CP5L3R9FirstPacketBound

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R8A9AfterGenerationBirth
import DGamma.CP5L3R9FirstRetirement
import DGamma.CP5L3R9PacketRetireReadback
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Every actual retirement packet of this stamp lies in the scanned interval
||| and therefore at or above the native minimum's physical position.
export
0 l3r9FirstPacketBound :
  {name, key, world, error : Type} -> {value : key -> Type} -> (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) -> (stamp : RegistrationGeneration name) ->
  (first : L3R9FirstRetirement (generationName stamp) (S (generationBirthOrdinal stamp)) tape) ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq tape) ->
  (0 same : generatedCurrent packet = stamp) -> (0 isRetire : generatedRemoval packet = False) ->
  LTE (retirementOrdinal first) (locatedActionOrdinal (generatedOccurrence packet))
l3r9FirstPacketBound nameEq tape stamp first packet same isRetire =
  retirementFirst first (locatedActionOrdinal (generatedOccurrence packet))
    (replace {p = \earlier => LT earlier (locatedActionOrdinal (generatedOccurrence packet))}
      (cong generationBirthOrdinal same) (l3r8A9AfterGenerationBirth nameEq packet))
    (trans (l3r9PacketRetireReadback nameEq tape packet isRetire)
      (cong (\generation => Just (ORetire (generationName generation))) same))
