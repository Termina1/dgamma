module DGamma.L2R79OldBeginRead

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
import DGamma.L2R79OldBeginBridge
import DGamma.L2R79OneCutRequests
import DGamma.L2R77ReadNativeRequestHead

%default total
%unbound_implicits off

||| Classify the original native Begin and retain the actual residual.
export
0 oldBeginRead : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (one : MixedPacketCut actual FZ) -> (two : MixedPacketCut actual (FS FZ)) ->
  (edge : Transition (segmentState one) (segmentState two) **
    (segmentRight one = MoreTransitions edge (segmentRight two),
     transitionAction edge = LBegin 2, transitionTag edge = LBeginTag))
oldBeginRead actual one two = case oldBeginBridge actual one two of
  (edge ** exact) => case readNativeRequestHead edge (segmentRight two) (LBegin 2) LBeginTag [(LAdvance 2, LFinishTag), (ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]
    (trans (sym (cong nativeRequests exact)) (oneCutRequests actual one)) of
    (action, tag, _) => (edge ** (exact, action, tag))
