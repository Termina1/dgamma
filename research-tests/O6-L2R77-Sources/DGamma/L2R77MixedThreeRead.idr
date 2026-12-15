module DGamma.L2R77MixedThreeRead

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

import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R76NativeRequestCount
import DGamma.L2R77NativeWidthTwo

%default total
%unbound_implicits off

||| First invert physical width on the successful k=3 replay. Then read
||| Retire and Remove, with tags, from those two actual indexed edges.
export
0 mixedThreeRead : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (three : MixedPacketRead actual (FS (FS FZ))) ->
  (mid : SystemState Nat Bool (\_ => Unit) Unit String **
    (retire : Transition (mixedInserted three) mid **
      (remove : Transition mid (replayedEnd (mixedCoreRest three)) **
        (replayedTape (mixedCoreRest three) = MoreTransitions retire (MoreTransitions remove NoTransitions),
         transitionAction retire = ORetire 5, transitionTag retire = ORetireTag,
         transitionAction remove = ORemove 5, transitionTag remove = ORemoveTag))))
mixedThreeRead {actual} three = case nativeWidthTwo (replayedTape (mixedCoreRest three))
  (trans (sym (nativeRequestCount (replayedTape (mixedCoreRest three)))) (cong length signatures)) of
  (mid ** (retire ** (remove ** exact))) =>
    case readNativeRequestHead retire (MoreTransitions remove NoTransitions) (ORetire 5) ORetireTag [(ORemove 5, ORemoveTag)]
      (trans (sym (cong nativeRequests exact)) signatures) of
      (ret, retTag, afterRetire) => case readNativeRequestHead remove NoTransitions (ORemove 5) ORemoveTag [] afterRetire of
        (rem, remTag, _) => (mid ** (retire ** (remove ** (exact, ret, retTag, rem, remTag))))
  where
    0 signatures : nativeRequests (replayedTape (mixedCoreRest three)) = [(ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]
    signatures = trans (replayedRequests (mixedCoreRest three)) (threeCutRequests actual (mixedCut three))
