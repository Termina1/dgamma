module DGamma.CP5L3R9ClosedGenerationMinimum

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5GeneratedRetirementTransportSpike
import DGamma.CP5L3R8PlacedRetirementPacket
import DGamma.CP5L3R9ClosedBirthAuthentication
import DGamma.CP5L3R9FirstClosedRetirement
import DGamma.CP5L3R9FirstRetirement
import DGamma.CP5L3R9GenerationMinimum
import DGamma.CP5L3R9LocateOrdinalReadback
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the first retirement of a closed, still-resident generation.
||| Its actual source fiber and current stamp come from the native prefix
||| scan; raw-name uniqueness identifies that stamp with the classified one.
export
0 l3r9ClosedGenerationMinimum :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq tape) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq tape) ->
  {stamp : RegistrationGeneration name} ->
  (closed : DeletedGenerationClassification name key world error value nameEq tape stamp) ->
  (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber @{nameEq} (generationName stamp) (registry finalState) = Just fiber) ->
  (0 owned : fiberParent fiber = ChildOf (deletedParent closed)) ->
  L3R9GenerationMinimum nameEq tape stamp
l3r9ClosedGenerationMinimum {name} {key} {world} {error} {value}
  nameEq keyEq protocol tape premises unique {stamp} closed fiber found owned =
  case l3r9LocateOrdinalReadback tape (retirementOrdinal first) (ORetire (generationName stamp)) (retirementReadback first) of
    (occurrence ** locatedAtFirst) =>
      case l3r8PlacedRetirementPacket nameEq keyEq tape
        (replayAligned (chainReplayCapital premises)) (replayInitialEmpty (chainReplayCapital premises))
        unique (generationName stamp) (deletedParent closed) fiber found owned occurrence of
        (packet ** (actorExact, kind, packetAtOccurrence)) =>
          MkL3R9GenerationMinimum first packet (trans packetAtOccurrence locatedAtFirst) kind
            (generatedPacketMatchesCurrentBirth name key world error value nameEq keyEq tape unique packet
              (generationName stamp) actorExact stamp (l3r9ClosedBirthAuthentication closed))
  where
    0 first : L3R9FirstRetirement (generationName stamp) (S (generationBirthOrdinal stamp)) tape
    first = l3r9FirstClosedRetirement nameEq keyEq protocol tape premises closed
