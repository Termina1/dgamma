module DGamma.L2R79BeginOldSplit

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R77MixedRootEdge
import DGamma.L2R78FinishPairPrefix
import DGamma.L2R79BeginPairPrefix
import DGamma.L2R79BeginWholePrefixLink

import DGamma.L2R75NativeRequests

%default total
%unbound_implicits off

||| Split the already reached k=2 tape at the actual preceding Begin.
||| Its Root and whole continuation are precisely those of that tape.
export
0 beginOldSplit :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (one : MixedPacketCut actual FZ) -> (two : MixedPacketRead actual (FS FZ)) ->
  (begin : Transition (segmentState one) (segmentState (mixedCut two))) ->
  (0 tailLink : segmentRight one = MoreTransitions begin (segmentRight (mixedCut two))) ->
  appendTransitions (beginPairPrefix actual one)
    (MoreTransitions begin (MoreTransitions (mixedRootEdge two)
      (appendTransitions (replayedTape (mixedCoreRest two)) (replayedTape (mixedSuffix two))))) = mixedPacketTape two
beginOldSplit {actual} one two begin tailLink =
  trans (sym (appendTransitionsAssociative (beginPairPrefix actual one) (MoreTransitions begin NoTransitions)
    (MoreTransitions (mixedRootEdge two) (appendTransitions (replayedTape (mixedCoreRest two)) (replayedTape (mixedSuffix two))))))
    (cong (\lead => appendTransitions lead (MoreTransitions (mixedRootEdge two)
      (appendTransitions (replayedTape (mixedCoreRest two)) (replayedTape (mixedSuffix two)))))
      (beginWholePrefixLink one (mixedCut two) begin tailLink))
