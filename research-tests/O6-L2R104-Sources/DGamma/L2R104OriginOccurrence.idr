module DGamma.L2R104OriginOccurrence

import Data.DPair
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
import DGamma.L2R104RelocatedActionAt
import DGamma.L2R104ActionWordAtLocated
import DGamma.L2R104LocateActionWord

%default total
%unbound_implicits off

||| Find the actual preimage in the original checked tape, retaining the
||| exact action and the rotated physical position, not just its raw name.
export
0 originOccurrence : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions a z} -> {0 root : Nat} -> {0 moving : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) original) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) -> (run : RelocatedTape birth cut) ->
  (0 oldWord : nativeRequests (cutSuffix cut) = (OInsert 5 (ChildOf 2) (relocatedChild run), OInsertTag) :: cursorControls (Just OwnerBegin)) ->
  (label : Action Nat Bool (\_ => Unit) Unit String) -> (seen : LocatedActionOccurrence label (reachedWholeTape cut run)) ->
  (prior : LocatedActionOccurrence label original ** locatedActionOrdinal prior = originSlot k (locatedActionOrdinal seen))
originOccurrence {original} birth {k} cut run oldWord label seen =
  locateActionWord original label (originSlot k (locatedActionOrdinal seen))
    (trans (relocatedActionAt birth cut run oldWord (locatedActionOrdinal seen)) (actionWordAtLocated label seen))
