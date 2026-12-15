module DGamma.L2R76FourCutRemoveStep

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R76FourCutRemove

%default total
%unbound_implicits off

||| The evaluation equation at the retained cut, with the original packet
||| endpoint; the matching transition on the mixed side comes separately.
export
0 fourCutRemoveStep : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (cut : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (ORemove 5) (segmentState cut) = Just (ORemoveTag, oldFamily actual 5)
fourCutRemoveStep actual cut = replace
  {p = \before => checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (ORemove 5) before = Just (ORemoveTag, oldFamily actual 5)}
  (sym (mkDPairInjectiveFst (fourCutRemove actual cut))) (removeEdge (passageOldPacket (reachedPassage actual)))
