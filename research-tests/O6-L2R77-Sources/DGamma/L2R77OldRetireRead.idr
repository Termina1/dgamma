module DGamma.L2R77OldRetireRead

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

%default total
%unbound_implicits off

||| Classify the original native link between the two supplied cuts.
export
0 oldRetireRead : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (three : MixedPacketCut actual (FS (FS FZ))) -> (four : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  (edge : Transition (segmentState three) (segmentState four) **
    (segmentRight three = MoreTransitions edge (segmentRight four),
     transitionAction edge = ORetire 5, transitionTag edge = ORetireTag))
oldRetireRead actual three four = case oldRetireBridge actual three four of
  (edge ** exact) => case readNativeRequestHead edge (segmentRight four) (ORetire 5) ORetireTag [(ORemove 5, ORemoveTag)]
    (trans (sym (cong nativeRequests exact)) (threeCutRequests actual three)) of
    (action, tag, _) => (edge ** (exact, action, tag))
