module DGamma.L2R79OneCutChildInsert

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R76NativeWidthOne
import DGamma.L2R77ReadNativeRequestHead

%default total
%unbound_implicits off

||| The count-one prefix contains exactly the actual checked Child Insert.
||| Read the edge at its native indices first; the original split fixes its label.
export
0 oneCutChildInsert :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (one : MixedPacketCut actual FZ) ->
  (edge : Transition (oldFamily actual 0) (segmentState one) **
    (segmentLeft one = MoreTransitions edge NoTransitions,
     transitionAction edge = OInsert 5 (ChildOf 2) (smallComponent False), transitionTag edge = OInsertTag))
oneCutChildInsert actual one = case nativeWidthOne (segmentLeft one) (segmentOffset one) of
  (edge ** exact) => case readNativeRequestHead edge (segmentRight one)
    (OInsert 5 (ChildOf 2) (smallComponent False)) OInsertTag
    [(LBegin 2, LBeginTag), (LAdvance 2, LFinishTag), (ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]
    (cong nativeRequests (trans (cong (\lead => appendTransitions lead (segmentRight one)) (sym exact)) (segmentExact one))) of
      (label, tag, _) => (edge ** (exact, label, tag))
