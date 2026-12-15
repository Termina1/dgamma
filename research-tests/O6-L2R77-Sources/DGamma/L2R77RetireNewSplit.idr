module DGamma.L2R77RetireNewSplit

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

||| Factor the exact k=3 replay tape as retained prefix, checked Root,
||| actual k=3 Retire and Remove, then the actual k=3 suffix.
export
0 retireNewSplit : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (three : MixedPacketRead actual (FS (FS FZ))) -> {mid : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (retire : Transition (mixedInserted three) mid) -> (drop : Transition mid (replayedEnd (mixedCoreRest three))) ->
  (0 coreExact : replayedTape (mixedCoreRest three) = MoreTransitions retire (MoreTransitions drop NoTransitions)) ->
  appendTransitions (retirePairPrefix actual (mixedCut three))
    (MoreTransitions (mixedRootEdge three) (MoreTransitions retire (MoreTransitions drop (replayedTape (mixedSuffix three))))) = mixedPacketTape three
retireNewSplit {actual} three retire drop coreExact =
  cong (\core => appendTransitions (retirePairPrefix actual (mixedCut three))
    (MoreTransitions (mixedRootEdge three) (appendTransitions core (replayedTape (mixedSuffix three))))) (sym coreExact)
