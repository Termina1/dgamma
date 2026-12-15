module DGamma.L2R77RetirePrefixLink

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

||| The count-four old prefix is the literal count-three prefix plus
||| the observed old Retire. Both factorizations have the same residual.
export
0 retirePrefixLink : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (three : MixedPacketCut actual (FS (FS FZ))) -> (four : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  (edge : Transition (segmentState three) (segmentState four)) ->
  (0 tailLink : segmentRight three = MoreTransitions edge (segmentRight four)) ->
  appendTransitions (segmentLeft three) (MoreTransitions edge NoTransitions) = segmentLeft four
retirePrefixLink three four edge tailLink =
  cancelNativeTail (appendTransitions (segmentLeft three) (MoreTransitions edge NoTransitions))
    (segmentLeft four) (segmentRight four)
    (trans (releaseAppendCount (segmentLeft three) (MoreTransitions edge NoTransitions))
      (trans (cong (+ 1) (segmentOffset three)) (sym (segmentOffset four))))
    (trans (appendTransitionsAssociative (segmentLeft three) (MoreTransitions edge NoTransitions) (segmentRight four))
      (trans (cong (appendTransitions (segmentLeft three)) (sym tailLink))
        (trans (segmentExact three) (sym (segmentExact four)))))
