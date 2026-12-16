module DGamma.L2R80OldYieldCheck

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R79OneCutResidual

%default total
%unbound_implicits off

||| The original fixture-dictionary Child Insert reaches the actual k=1 cut.
export
0 oldYieldCheck :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (one : MixedPacketCut actual FZ) ->
  checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 5 (ChildOf 2) (smallComponent False)) (oldFamily actual 0) = Just (OInsertTag, segmentState one)
oldYieldCheck actual one = trans (insertEdge (passageOldPacket (reachedPassage actual)))
  (cong (\after => Just (OInsertTag, after)) (sym (mkDPairInjectiveFst (oneCutResidual actual one))))
