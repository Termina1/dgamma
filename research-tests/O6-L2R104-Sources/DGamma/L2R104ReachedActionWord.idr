module DGamma.L2R104ReachedActionWord

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100ReachedWholeTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R104NativeActionWord
import DGamma.L2R104NativeActionAppend

%default total
%unbound_implicits off

||| Use the reached packet word and actual original/reached suffix word
||| equality. The common prefix is the exact same tape, not just its count.
export
0 reachedActionWord : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions a z} -> {0 root : Nat} -> {0 moving : Component Bool (\_ => Unit) Unit String} ->
  {0 birth : LocatedActionOccurrence (OInsert root Root moving) original} -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) -> (run : RelocatedTape birth cut) ->
  nativeActionWord (reachedWholeTape cut run) = nativeActionWord (cutPrefix cut) ++
    (OInsert root Root moving :: OInsert 5 (ChildOf 2) (relocatedChild run) :: LBegin 2 :: LAdvance 2 :: ORetire 5 :: ORemove 5 ::
      nativeActionWord (afterActionOccurrence birth))
reachedActionWord cut run =
  trans (nativeActionAppend (cutPrefix cut) (appendTransitions packet replay))
    (cong (nativeActionWord (cutPrefix cut) ++) (trans (nativeActionAppend packet replay)
      (cong2 (++) (cong (map fst) (reachedWord (physicalPacket (relocatedPacket run))))
        (cong (map fst) (sym (suffixSameWord (relocatedSuffix run)))))))
  where
    0 packet : Transitions (cutState cut) (removalState (physicalPacket (relocatedPacket run)))
    packet = reachedSegment (physicalPacket (relocatedPacket run))

    0 replay : Transitions (removalState (physicalPacket (relocatedPacket run))) (suffixDestination (relocatedSuffix run))
    replay = suffixTape (relocatedSuffix run)
