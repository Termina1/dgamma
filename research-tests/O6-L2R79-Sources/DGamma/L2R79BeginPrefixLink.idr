module DGamma.L2R79BeginPrefixLink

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

||| The count-two old prefix is the literal count-one prefix plus
||| the observed old Begin. Both factorizations have the same residual.
export
0 beginPrefixLink : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (one : MixedPacketCut actual FZ) -> (two : MixedPacketCut actual (FS FZ)) ->
  (edge : Transition (segmentState one) (segmentState two)) ->
  (0 tailLink : segmentRight one = MoreTransitions edge (segmentRight two)) ->
  appendTransitions (segmentLeft one) (MoreTransitions edge NoTransitions) = segmentLeft two
beginPrefixLink one two edge tailLink =
  cancelNativeTail (appendTransitions (segmentLeft one) (MoreTransitions edge NoTransitions))
    (segmentLeft two) (segmentRight two)
    (trans (releaseAppendCount (segmentLeft one) (MoreTransitions edge NoTransitions))
      (trans (cong (+ 1) (segmentOffset one)) (sym (segmentOffset two))))
    (trans (appendTransitionsAssociative (segmentLeft one) (MoreTransitions edge NoTransitions) (segmentRight two))
      (trans (cong (appendTransitions (segmentLeft one)) (sym tailLink))
        (trans (segmentExact one) (sym (segmentExact two)))))
