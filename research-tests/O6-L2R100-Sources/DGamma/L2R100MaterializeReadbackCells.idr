module DGamma.L2R100MaterializeReadbackCells

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R93PacketActionForm
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R97NativeBeginAt
import DGamma.L2R97NativeFinishAt
import DGamma.L2R98NativeRemoveAt
import DGamma.L2R98NativeRetireAt
import DGamma.L2R99OriginalChildObservation
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100PackNativeReadbacks
import DGamma.L2R100PacketReadbackCells
import DGamma.L2R100RecognizedControlLabel

%default total
%unbound_implicits off

||| Consume the finite cell view. Individual source label proofs are
||| eliminated separately before the explicit-cell packer sees them.
export
materializeReadbackCells : {root : Nat} -> {moving : Component Bool (\_ => Unit) Unit String} ->
  {0 child : Component Bool (\_ => Unit) Unit String} ->
  {0 a, z, late : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 core : Transitions a z} -> {0 lateEdge : Transition z late} ->
  PacketReadbackCells root moving child core lateEdge ->
  ExternalPacketTape (fst (packetEdgeDictionaries lateEdge)) (snd (packetEdgeDictionaries lateEdge)) root moving child core lateEdge
materializeReadbackCells {root} {moving} {a} {z} {late}
    (LinkedReadbackCells en ek {b} {oldOpened} {oldFinished} {oldRetired} {openedOwnerRow}
      original seen beginEdge finishEdge retireEdge removeEdge lateEdge lateLabel
      beginSeen finishSeen retireSeen removeSeen early childTarget opened finished retired removed
      earlyCheck childCheck begin finish retire remove) =
  packNativeReadbacks en ek root moving {a} {b} {oldOpened} {oldFinished} {oldRetired} {z} {late} {openedOwnerRow}
    original seen beginEdge finishEdge retireEdge removeEdge lateEdge lateLabel
    (recognizedControlLabel {slot = OwnerBegin} {action = transitionAction beginEdge} (formOf beginEdge beginSeen))
    (recognizedControlLabel {slot = OwnerFinish} {action = transitionAction finishEdge} (formOf finishEdge finishSeen))
    (recognizedControlLabel {slot = ChildRetire} {action = transitionAction retireEdge} (formOf retireEdge retireSeen))
    (recognizedControlLabel {slot = ChildRemove} {action = transitionAction removeEdge} (formOf removeEdge removeSeen))
    early childTarget opened finished retired removed earlyCheck childCheck begin finish retire remove
  where
    0 formOf : {0 p, q : SystemState Nat Bool (\_ => Unit) Unit String} -> (edge : Transition p q) ->
      {0 slot : PacketSlot} -> PacketEdge slot edge -> PacketActionForm slot (transitionAction edge)
    formOf edge (SeenPacketEdge form _ _) = form
