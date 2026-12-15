module DGamma.L2R78OldFinishBridge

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
import DGamma.L2R77ThreeCutResidual
import DGamma.L2R77BridgeResiduals

import DGamma.L2R78NativePacketFinish
import DGamma.L2R78TwoCutResidual

%default total
%unbound_implicits off

||| The old Finish links the actual count-two and count-three cuts.
export
0 oldFinishBridge : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (two : MixedPacketCut actual (FS FZ)) -> (three : MixedPacketCut actual (FS (FS FZ))) ->
  (edge : Transition (segmentState two) (segmentState three) **
    segmentRight two = MoreTransitions edge (segmentRight three))
oldFinishBridge actual two three =
  bridgeResiduals (packetFinish (oldFamily actual) (passageOldPacket (reachedPassage actual)))
    (MoreTransitions (packetRetire (oldFamily actual) (passageOldPacket (reachedPassage actual)))
      (MoreTransitions (packetRemove (oldFamily actual) (passageOldPacket (reachedPassage actual))) NoTransitions))
    (segmentState two ** segmentRight two) (segmentState three ** segmentRight three)
    (twoCutResidual actual two) (threeCutResidual actual three)
