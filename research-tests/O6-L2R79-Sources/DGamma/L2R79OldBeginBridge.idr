module DGamma.L2R79OldBeginBridge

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
import DGamma.L2R79OneCutResidual
import DGamma.L2R79NativePacketBegin

%default total
%unbound_implicits off

||| The old Begin links the literal count-one and count-two cuts.
export
0 oldBeginBridge : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (one : MixedPacketCut actual FZ) -> (two : MixedPacketCut actual (FS FZ)) ->
  (edge : Transition (segmentState one) (segmentState two) **
    segmentRight one = MoreTransitions edge (segmentRight two))
oldBeginBridge actual one two =
  bridgeResiduals (packetBegin (oldFamily actual) (passageOldPacket (reachedPassage actual)))
    (MoreTransitions (packetFinish (oldFamily actual) (passageOldPacket (reachedPassage actual)))
      (MoreTransitions (packetRetire (oldFamily actual) (passageOldPacket (reachedPassage actual)))
      (MoreTransitions (packetRemove (oldFamily actual) (passageOldPacket (reachedPassage actual))) NoTransitions)))
    (segmentState one ** segmentRight one) (segmentState two ** segmentRight two)
    (oneCutResidual actual one) (twoCutResidual actual two)
