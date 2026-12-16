module DGamma.L2R104RelocatedRawNameAt

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100ReachedWholeTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R101CursorControls
import DGamma.L2R104OriginSlot
import DGamma.L2R104RawObservedName
import DGamma.L2R104RawNameAtWord
import DGamma.L2R104RelocatedActionAt

%default total
%unbound_implicits off

||| Position-indexed preservation of all raw insertion names, with no
||| filter for roots, surviving rows, or currently allocated children.
export
0 relocatedRawNameAt : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions a z} -> {0 root : Nat} -> {0 moving : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) original) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) -> (run : RelocatedTape birth cut) ->
  (0 oldWord : nativeRequests (cutSuffix cut) = (OInsert 5 (ChildOf 2) (relocatedChild run), OInsertTag) :: cursorControls (Just OwnerBegin)) ->
  (slot : Nat) -> rawInsertionNameAt Nat Bool Unit String (\_ => Unit) (originSlot k slot) original =
    rawInsertionNameAt Nat Bool Unit String (\_ => Unit) slot (reachedWholeTape cut run)
relocatedRawNameAt {original} birth {k} cut run oldWord slot =
  trans (rawNameAtWord original (originSlot k slot))
    (trans (cong rawObservedName (relocatedActionAt birth cut run oldWord slot))
      (sym (rawNameAtWord (reachedWholeTape cut run) slot)))
