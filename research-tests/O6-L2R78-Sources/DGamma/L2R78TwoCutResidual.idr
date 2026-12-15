module DGamma.L2R78TwoCutResidual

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

import DGamma.L2R78NativePacketFinish

%default total
%unbound_implicits off

||| Invert the count-two original residual by physical offset, retaining
||| the exact three-edge Finish/Retire/Remove spine and its source state.
export
0 twoCutResidual : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (cut : MixedPacketCut actual (FS FZ)) ->
  the (mid : SystemState Nat Bool (\_ => Unit) Unit String ** Transitions mid (oldFamily actual 5))
    (segmentState cut ** segmentRight cut) =
  (oldFamily actual 2 ** MoreTransitions (packetFinish (oldFamily actual) (passageOldPacket (reachedPassage actual))) (MoreTransitions (packetRetire (oldFamily actual) (passageOldPacket (reachedPassage actual)))
    (MoreTransitions (packetRemove (oldFamily actual) (passageOldPacket (reachedPassage actual))) NoTransitions)))
twoCutResidual actual cut = justInjective
  (trans (sym (nativeResidualAppend (segmentLeft cut) (segmentRight cut)))
    (trans (cong2 nativeResidual (segmentOffset cut) (segmentExact cut)) Refl))
