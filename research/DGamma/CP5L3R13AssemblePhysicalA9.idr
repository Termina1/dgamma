module DGamma.CP5L3R13AssemblePhysicalA9

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13ControlRowTransport
import DGamma.CP5L3R13PacketRow
import DGamma.CP5L3R13TransportControlPacket
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlHeadWitness
import DGamma.CP5L3R13ReadControlPacket
import DGamma.CP5L3R13ReifyControlPacket
import DGamma.CP5L3R13ReifyScannedControl
import DGamma.CP5L3R13ScannedControl
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Sufficient criterion, not a restriction on the paper's notion of A9.
||| The inverse/order fields here use physical ordinals, not proof identity.
public export
0 l3r13AssemblePhysicalA9 :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  L3R13ControlRowTransport (generationForward renaming) (l3r13ControlRoster nameEq 0 [] left) (l3r13ControlRoster nameEq 0 [] right) ->
  L3R13ControlRowTransport (generationBackward renaming) (l3r13ControlRoster nameEq 0 [] right) (l3r13ControlRoster nameEq 0 [] left) ->
  GeneratedOrchestrationMatched name key world error value nameEq left right renaming
l3r13AssemblePhysicalA9 {name} {key} {world} {error} {value} nameEq left right renaming forward backward =
  MkGeneratedOrchestrationMatched
    (\p => DPair.fst (send p)) (\p => DPair.fst (receive p))
    (\p => cong (\row => fst (snd row)) (DPair.snd (send p)))
    (\p => sym (cong (\row => snd (snd row)) (DPair.snd (send p))))
    (\p => cong (\row => fst (snd row)) (DPair.snd (receive p)))
    (\p => sym (cong (\row => snd (snd row)) (DPair.snd (receive p))))
    (\p => trans (backwardOrdinal (DPair.fst (send p))) (forwardOrdinal p))
    (\p => trans (forwardOrdinal (DPair.fst (receive p))) (backwardOrdinal p))
    (\earlier, later, ordered => rewrite forwardOrdinal earlier in rewrite forwardOrdinal later in ordered)
    (\earlier, later, ordered => rewrite backwardOrdinal earlier in rewrite backwardOrdinal later in ordered)
  where
    0 send : (source : LocatedGeneratedOrchestration name key world error value nameEq left) ->
      (target : LocatedGeneratedOrchestration name key world error value nameEq right **
        l3r13PacketRow target = (locatedActionOrdinal (generatedOccurrence source), generatedRemoval source,
          generationForward renaming (generatedCurrent source)))
    send = l3r13TransportControlPacket nameEq left right (generationForward renaming) forward

    0 receive : (source : LocatedGeneratedOrchestration name key world error value nameEq right) ->
      (target : LocatedGeneratedOrchestration name key world error value nameEq left **
        l3r13PacketRow target = (locatedActionOrdinal (generatedOccurrence source), generatedRemoval source,
          generationBackward renaming (generatedCurrent source)))
    receive = l3r13TransportControlPacket nameEq right left (generationBackward renaming) backward

    0 forwardOrdinal : (p : LocatedGeneratedOrchestration name key world error value nameEq left) ->
      locatedActionOrdinal (generatedOccurrence (DPair.fst (send p))) = locatedActionOrdinal (generatedOccurrence p)
    forwardOrdinal p = cong fst (DPair.snd (send p))

    0 backwardOrdinal : (p : LocatedGeneratedOrchestration name key world error value nameEq right) ->
      locatedActionOrdinal (generatedOccurrence (DPair.fst (receive p))) = locatedActionOrdinal (generatedOccurrence p)
    backwardOrdinal p = cong fst (DPair.snd (receive p))
