module DGamma.L2R77RetireOldSplit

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

import DGamma.L2R75MixedPacketTape
import DGamma.L2R76RemovePairPrefix
import DGamma.L2R76MixedRemovePairSplit
import DGamma.L2R77RetirePairPrefix
import DGamma.L2R77MixedRootEdge
import DGamma.L2R77RetirePrefixLink

%default total
%unbound_implicits off

||| Factor the exact k=4 tape as retained prefix, old Retire, its checked
||| Root, the actual k=4 Remove, then the actual k=4 suffix.
export
0 retireOldSplit : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (three : MixedPacketCut actual (FS (FS FZ))) -> (four : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  (retire : Transition (segmentState three) (segmentState (mixedCut four))) ->
  (drop : Transition (mixedInserted four) (replayedEnd (mixedCoreRest four))) ->
  (0 tailLink : segmentRight three = MoreTransitions retire (segmentRight (mixedCut four))) ->
  (0 removeSplit : replayedTape (mixedCoreRest four) = MoreTransitions drop NoTransitions) ->
  appendTransitions (retirePairPrefix actual three)
    (MoreTransitions retire (MoreTransitions (mixedRootEdge four) (MoreTransitions drop (replayedTape (mixedSuffix four))))) = mixedPacketTape four
retireOldSplit {actual} three four retire drop tailLink removeSplit =
  trans (sym (appendTransitionsAssociative (retirePairPrefix actual three) (MoreTransitions retire NoTransitions) following))
    (trans (cong (\pre => appendTransitions pre following) prefixLink) (mixedRemovePairSplit four drop removeSplit))
  where
    0 following : Transitions (segmentState (mixedCut four)) (replayedEnd (mixedSuffix four))
    following = MoreTransitions (mixedRootEdge four) (MoreTransitions drop (replayedTape (mixedSuffix four)))

    0 prefixLink : appendTransitions (retirePairPrefix actual three) (MoreTransitions retire NoTransitions) =
      removePairPrefix actual (mixedCut four)
    prefixLink = trans (appendTransitionsAssociative (passagePrefix (reachedPassage actual)) (segmentLeft three) (MoreTransitions retire NoTransitions))
      (cong (appendTransitions (passagePrefix (reachedPassage actual))) (retirePrefixLink three (mixedCut four) retire tailLink))
