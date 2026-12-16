module DGamma.L2R100PacketAtScreen

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine
import DGamma.L2R99OriginalChildObservation
import DGamma.L2R99RelocatedNativePacket
import DGamma.L2R99ScreenedNativeRelocation
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100FlattenNativeReadbacks
import DGamma.L2R100MaterializeReadbackCells
import DGamma.L2R100PacketReadbackCells

%default total
%unbound_implicits off

||| Consume the one positive R99 result, carrying its original whole
||| screen and exact original tape index through phased materialization.
export
packetAtScreen : {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {root : Nat} ->
  {moving : Component Bool (\_ => Unit) Unit String} -> {0 screen : Bool} ->
  {0 a, z, late : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 core : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) core} -> {0 lateEdge : Transition z late} ->
  ScreenedNativeRelocation sn sk root moving screen trail lateEdge ->
  (child : Component Bool (\_ => Unit) Unit String **
    Subset (ExternalPacketTape (fst (packetEdgeDictionaries lateEdge)) (snd (packetEdgeDictionaries lateEdge))
      root moving child core lateEdge) (\_ => screen = True))
packetAtScreen {root} {moving} {screen} (ScreenedNativePacketReached {observation} positive packet) =
  packetFromCells (flattenNativeReadbacks {root} {moving} packet) positive
  where
    packetFromCells : {0 a, z, late : SystemState Nat Bool (\_ => Unit) Unit String} ->
      {0 original : Transitions a z} -> {0 edge : Transition z late} -> {0 child : Component Bool (\_ => Unit) Unit String} ->
      PacketReadbackCells root moving child original edge -> (0 passed : screen = True) ->
      (actualChild : Component Bool (\_ => Unit) Unit String **
        Subset (ExternalPacketTape (fst (packetEdgeDictionaries edge)) (snd (packetEdgeDictionaries edge))
          root moving actualChild original edge) (\_ => screen = True))
    packetFromCells (LinkedReadbackCells en ek oldChild observed beginEdge finishEdge retireEdge removeEdge edge edgeLabel
        beginSeen finishSeen retireSeen removeSeen early childTarget opened finished retired removed
        earlyCheck childCheck begin finish retire remove) passed =
      (observedChild observed ** Element (materializeReadbackCells {root} {moving}
        (LinkedReadbackCells en ek oldChild observed beginEdge finishEdge retireEdge removeEdge edge edgeLabel
          beginSeen finishSeen retireSeen removeSeen early childTarget opened finished retired removed
          earlyCheck childCheck begin finish retire remove)) passed)
