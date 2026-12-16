module DGamma.L2R78MixedTwoRead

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
import DGamma.L2R78TwoCutRequests
import DGamma.L2R77ReadNativeRequestHead

import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R76NativeRequestCount
import DGamma.L2R78NativeWidthThree

%default total
%unbound_implicits off

||| Invert width on the successful k=2 tape first, then read all three
||| requests from those indexed edges. The replay chooses the endpoints.
export
0 mixedTwoRead : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (two : MixedPacketRead actual (FS FZ)) ->
  (finished : SystemState Nat Bool (\_ => Unit) Unit String **
    (retired : SystemState Nat Bool (\_ => Unit) Unit String **
      (finish : Transition (mixedInserted two) finished **
        (retire : Transition finished retired **
          (remove : Transition retired (replayedEnd (mixedCoreRest two)) **
            (replayedTape (mixedCoreRest two) = MoreTransitions finish (MoreTransitions retire (MoreTransitions remove NoTransitions)),
             transitionAction finish = LAdvance 2, transitionTag finish = LFinishTag,
             transitionAction retire = ORetire 5, transitionTag retire = ORetireTag,
             transitionAction remove = ORemove 5, transitionTag remove = ORemoveTag))))))
mixedTwoRead {actual} two = case nativeWidthThree (replayedTape (mixedCoreRest two))
  (trans (sym (nativeRequestCount (replayedTape (mixedCoreRest two)))) (cong length signatures)) of
  (finished ** (retired ** (finish ** (retire ** (remove ** exact))))) =>
    case readNativeRequestHead finish (MoreTransitions retire (MoreTransitions remove NoTransitions))
      (LAdvance 2) LFinishTag [(ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]
      (trans (sym (cong nativeRequests exact)) signatures) of
      (fin, finTag, afterFinish) => case readNativeRequestHead retire (MoreTransitions remove NoTransitions)
        (ORetire 5) ORetireTag [(ORemove 5, ORemoveTag)] afterFinish of
        (ret, retTag, afterRetire) => case readNativeRequestHead remove NoTransitions (ORemove 5) ORemoveTag [] afterRetire of
          (rem, remTag, _) => (finished ** (retired ** (finish ** (retire ** (remove ** (exact, fin, finTag, ret, retTag, rem, remTag))))))
  where
    0 signatures : nativeRequests (replayedTape (mixedCoreRest two)) =
      [(LAdvance 2, LFinishTag), (ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]
    signatures = trans (replayedRequests (mixedCoreRest two)) (twoCutRequests actual (mixedCut two))
