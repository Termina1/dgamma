module DGamma.R220PairControlRows

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13PacketRow
import DGamma.CP5L3R13ReadControlPacket
import DGamma.CP5L3R13ReifyControlPacket
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
ControlRow : Type -> Type
ControlRow name = (Nat, Bool, RegistrationGeneration name)

public export
mapControlRow : {0 name : Type} -> (Nat -> Nat) -> (RegistrationGeneration name -> RegistrationGeneration name) ->
  ControlRow name -> ControlRow name
mapControlRow position stamp (site, kind, current) = (position site, kind, stamp current)

0 transportControl :
  {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  {0 initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  (0 nameEq : DecEq name) -> (0 source : Transitions initial sourceEnd) ->
  (0 target : Transitions initial targetEnd) -> (0 position : Nat -> Nat) ->
  (0 stamp : RegistrationGeneration name -> RegistrationGeneration name) ->
  (0 mapRow : (row : ControlRow name) -> Elem row (l3r13ControlRoster nameEq 0 [] source) ->
    Elem (mapControlRow position stamp row) (l3r13ControlRoster nameEq 0 [] target)) ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq source) ->
  (peer : LocatedGeneratedOrchestration name key world error value nameEq target **
    l3r13PacketRow peer = (position (locatedActionOrdinal (generatedOccurrence packet)),
      generatedRemoval packet, stamp (generatedCurrent packet)))
transportControl nameEq source target position stamp mapRow packet =
  l3r13ReifyControlPacket nameEq target
    (mapRow (l3r13PacketRow packet) (l3r13ReadControlPacket nameEq source packet))

||| The physical permutation transports only selected rows. It need not
||| preserve order, and rows for external operations are not its domain.
export
0 pairControlRows :
  {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  {0 initial, leftEnd, rightEnd : SystemState name key value world error} ->
  (0 nameEq : DecEq name) -> (0 left : Transitions initial leftEnd) ->
  (0 right : Transitions initial rightEnd) ->
  (0 generations : RegistrationGenerationBijection name) -> (0 slots : NameBijection Nat) ->
  (0 forward : (row : ControlRow name) -> Elem row (l3r13ControlRoster nameEq 0 [] left) ->
    Elem (mapControlRow (renameForward slots) (generationForward generations) row)
      (l3r13ControlRoster nameEq 0 [] right)) ->
  (0 backward : (row : ControlRow name) -> Elem row (l3r13ControlRoster nameEq 0 [] right) ->
    Elem (mapControlRow (renameBackward slots) (generationBackward generations) row)
      (l3r13ControlRoster nameEq 0 [] left)) ->
  GeneratedOrchestrationPaired name key world error value nameEq left right generations
pairControlRows {name} {key} {world} {error} {value} nameEq left right generations slots forward backward =
  MkGeneratedOrchestrationPaired
    (\packet => DPair.fst (send packet)) (\packet => DPair.fst (receive packet))
    (\packet => cong (\row => fst (snd row)) (DPair.snd (send packet)))
    (\packet => sym (cong (\row => snd (snd row)) (DPair.snd (send packet))))
    (\packet => cong (\row => fst (snd row)) (DPair.snd (receive packet)))
    (\packet => sym (cong (\row => snd (snd row)) (DPair.snd (receive packet))))
    (\packet => trans (receiveSlot (DPair.fst (send packet)))
      (trans (cong (renameBackward slots) (sendSlot packet))
        (renameLeftInverse slots (locatedActionOrdinal (generatedOccurrence packet)))))
    (\packet => trans (sendSlot (DPair.fst (receive packet)))
      (trans (cong (renameForward slots) (receiveSlot packet))
        (renameRightInverse slots (locatedActionOrdinal (generatedOccurrence packet)))))
  where
    0 send : (packet : LocatedGeneratedOrchestration name key world error value nameEq left) ->
      (peer : LocatedGeneratedOrchestration name key world error value nameEq right **
        l3r13PacketRow peer = (renameForward slots (locatedActionOrdinal (generatedOccurrence packet)),
          generatedRemoval packet, generationForward generations (generatedCurrent packet)))
    send = transportControl nameEq left right (renameForward slots) (generationForward generations) forward

    0 receive : (packet : LocatedGeneratedOrchestration name key world error value nameEq right) ->
      (peer : LocatedGeneratedOrchestration name key world error value nameEq left **
        l3r13PacketRow peer = (renameBackward slots (locatedActionOrdinal (generatedOccurrence packet)),
          generatedRemoval packet, generationBackward generations (generatedCurrent packet)))
    receive = transportControl nameEq right left (renameBackward slots) (generationBackward generations) backward

    0 sendSlot : (packet : LocatedGeneratedOrchestration name key world error value nameEq left) ->
      locatedActionOrdinal (generatedOccurrence (DPair.fst (send packet))) =
        renameForward slots (locatedActionOrdinal (generatedOccurrence packet))
    sendSlot packet = cong fst (DPair.snd (send packet))

    0 receiveSlot : (packet : LocatedGeneratedOrchestration name key world error value nameEq right) ->
      locatedActionOrdinal (generatedOccurrence (DPair.fst (receive packet))) =
        renameBackward slots (locatedActionOrdinal (generatedOccurrence packet))
    receiveSlot packet = cong fst (DPair.snd (receive packet))
