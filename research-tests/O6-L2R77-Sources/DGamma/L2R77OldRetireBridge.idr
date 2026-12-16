module DGamma.L2R77OldRetireBridge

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

%default total
%unbound_implicits off

||| The actual old Retire links the two supplied native cuts. Its tail
||| is literally the count-four residual, not an equal-word recreation.
export
0 oldRetireBridge : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (three : MixedPacketCut actual (FS (FS FZ))) -> (four : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  (edge : Transition (segmentState three) (segmentState four) **
    segmentRight three = MoreTransitions edge (segmentRight four))
oldRetireBridge actual three four =
  bridgeResiduals (packetRetire (oldFamily actual) (passageOldPacket (reachedPassage actual)))
    (MoreTransitions (packetRemove (oldFamily actual) (passageOldPacket (reachedPassage actual))) NoTransitions)
    (segmentState three ** segmentRight three) (segmentState four ** segmentRight four)
    (threeCutResidual actual three) (fourCutRemove actual four)
