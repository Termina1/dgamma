module DGamma.L2R78FinishOldSplit

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.L2R2SmallStates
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

import DGamma.L2R75NativeRequests

import DGamma.L2R77RetirePairPrefix
import DGamma.L2R77RetireNewSplit
import DGamma.L2R78FinishPrefixLink

%default total
%unbound_implicits off

||| Split the k=3 retained prefix at the genuine old Finish. Its actual
||| Root, Retire and Remove remain those of the already reached tape.
export
0 finishOldSplit :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (two : MixedPacketCut actual (FS FZ)) -> (three : MixedPacketRead actual (FS (FS FZ))) ->
  {retired : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (finish : Transition (segmentState two) (segmentState (mixedCut three))) ->
  (retire : Transition (mixedInserted three) retired) -> (drop : Transition retired (replayedEnd (mixedCoreRest three))) ->
  (0 tailLink : segmentRight two = MoreTransitions finish (segmentRight (mixedCut three))) ->
  (0 restExact : replayedTape (mixedCoreRest three) = MoreTransitions retire (MoreTransitions drop NoTransitions)) ->
  appendTransitions (finishPairPrefix actual two)
    (MoreTransitions finish (MoreTransitions (mixedRootEdge three) (MoreTransitions retire
      (MoreTransitions drop (replayedTape (mixedSuffix three)))))) = mixedPacketTape three
finishOldSplit {actual} two three finish retire drop tailLink restExact =
  trans (sym (appendTransitionsAssociative (finishPairPrefix actual two) (MoreTransitions finish NoTransitions) following))
    (trans (cong (\pre => appendTransitions pre following) prefixLink) (retireNewSplit three retire drop restExact))
  where
    0 following : Transitions (segmentState (mixedCut three)) (replayedEnd (mixedSuffix three))
    following = MoreTransitions (mixedRootEdge three) (MoreTransitions retire (MoreTransitions drop (replayedTape (mixedSuffix three))))

    0 prefixLink : appendTransitions (finishPairPrefix actual two) (MoreTransitions finish NoTransitions) =
      retirePairPrefix actual (mixedCut three)
    prefixLink = trans (appendTransitionsAssociative (passagePrefix (reachedPassage actual)) (segmentLeft two) (MoreTransitions finish NoTransitions))
      (cong (appendTransitions (passagePrefix (reachedPassage actual))) (finishPrefixLink two (mixedCut three) finish tailLink))
