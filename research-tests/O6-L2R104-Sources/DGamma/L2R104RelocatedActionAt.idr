module DGamma.L2R104RelocatedActionAt

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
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
import DGamma.L2R104WordAt
import DGamma.L2R104RotatedWordAt
import DGamma.L2R104NativeActionWord
import DGamma.L2R104NativeActionLength
import DGamma.L2R104OriginalActionWord
import DGamma.L2R104ReachedActionWord

%default total
%unbound_implicits off

||| For every reached physical position, identify the identical original
||| action at its old position, including parent and component on births.
||| Outside the six slots this is identity, even beyond the end of tape.
export
0 relocatedActionAt : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions a z} -> {0 root : Nat} -> {0 moving : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) original) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) -> (run : RelocatedTape birth cut) ->
  (0 oldWord : nativeRequests (cutSuffix cut) = (OInsert 5 (ChildOf 2) (relocatedChild run), OInsertTag) :: cursorControls (Just OwnerBegin)) ->
  (slot : Nat) -> wordAt (originSlot k slot) (nativeActionWord original) =
    wordAt slot (nativeActionWord (reachedWholeTape cut run))
relocatedActionAt {root} {moving} birth {k} cut run oldWord slot =
  trans (cong2 wordAt (cong (\n => originSlot n slot) (sym wordPrefixLength)) (originalActionWord birth cut run oldWord))
    (trans (rotatedWordAt (nativeActionWord (cutPrefix cut)) (OInsert 5 (ChildOf 2) (relocatedChild run))
      (LBegin 2) (LAdvance 2) (ORetire 5) (ORemove 5) (OInsert root Root moving) (nativeActionWord (afterActionOccurrence birth)) slot)
      (cong (wordAt slot) (sym (reachedActionWord cut run))))
  where
    0 wordPrefixLength : length (nativeActionWord (cutPrefix cut)) = k
    wordPrefixLength = trans (nativeActionLength (cutPrefix cut)) (cutCount cut)
