module DGamma.L2R78FinishPrefixLink

import Data.DPair
import Data.Fin
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R76NativeResidual
import DGamma.L2R76NativeResidualAppend
import DGamma.L2R76NativePacketRemove
import DGamma.L2R77NativePacketRetire

import DGamma.Coeffects
import DGamma.Effects
import DGamma.L2R2SmallStates
import DGamma.L2R76FourCutRemove
import DGamma.L2R77ThreeCutResidual
import DGamma.L2R77BridgeResiduals

import DGamma.L2R75NativeRequests
import DGamma.L2R77OldRetireBridge
import DGamma.L2R77ThreeCutRequests
import DGamma.L2R77ReadNativeRequestHead

import DGamma.L2R18ReleaseInterval
import DGamma.L2R77CancelNativeTail

%default total
%unbound_implicits off

||| The count-three old prefix is the literal count-two prefix plus
||| the observed old Finish. Both factorizations have the same residual.
export
0 finishPrefixLink : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (two : MixedPacketCut actual (FS FZ)) -> (three : MixedPacketCut actual (FS (FS FZ))) ->
  (edge : Transition (segmentState two) (segmentState three)) ->
  (0 tailLink : segmentRight two = MoreTransitions edge (segmentRight three)) ->
  appendTransitions (segmentLeft two) (MoreTransitions edge NoTransitions) = segmentLeft three
finishPrefixLink two three edge tailLink =
  cancelNativeTail (appendTransitions (segmentLeft two) (MoreTransitions edge NoTransitions))
    (segmentLeft three) (segmentRight three)
    (trans (releaseAppendCount (segmentLeft two) (MoreTransitions edge NoTransitions))
      (trans (cong (+ 1) (segmentOffset two)) (sym (segmentOffset three))))
    (trans (appendTransitionsAssociative (segmentLeft two) (MoreTransitions edge NoTransitions) (segmentRight three))
      (trans (cong (appendTransitions (segmentLeft two)) (sym tailLink))
        (trans (segmentExact two) (sym (segmentExact three)))))
