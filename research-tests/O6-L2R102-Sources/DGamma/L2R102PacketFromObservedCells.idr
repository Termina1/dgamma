module DGamma.L2R102PacketFromObservedCells

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R75NativeRequests
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R99OriginalChildObservation
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100MaterializeReadbackCells
import DGamma.L2R100PacketReadbackCells
import DGamma.L2R101CursorControls
import DGamma.L2R102ReadOriginalCells

%default total
%unbound_implicits off

||| Use a single flat cell value for both the original evidence and the
||| reached packet. Its observed child indexes the word and packet alike.
export
packetFromObservedCells : {root : Nat} -> {moving : Component Bool (\_ => Unit) Unit String} ->
  {0 child : Component Bool (\_ => Unit) Unit String} ->
  {0 a, z, late : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 core : Transitions a z} -> {0 lateEdge : Transition z late} ->
  PacketReadbackCells root moving child core lateEdge ->
  (actual : Component Bool (\_ => Unit) Unit String **
    Subset (ExternalPacketTape (fst (packetEdgeDictionaries lateEdge)) (snd (packetEdgeDictionaries lateEdge))
      root moving actual core lateEdge) (\_ =>
        (nativeRequests core = (OInsert 5 (ChildOf 2) actual, OInsertTag) :: cursorControls (Just OwnerBegin),
          EmptyChildPayload actual)))
packetFromObservedCells {root} {moving}
    cells@(LinkedReadbackCells _ _ _ seen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) =
  (observedChild seen ** Element (materializeReadbackCells {root} {moving} cells) (readOriginalCells cells))
