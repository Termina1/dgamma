module DGamma.L2R77RetireWholePrefixLink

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

||| Lift the native core prefix link through the unchanged pre-core tape.
||| This relates the physical prefixes used by the two ranked checks.
export
0 retireWholePrefixLink : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (three : MixedPacketCut actual (FS (FS FZ))) -> (four : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  (edge : Transition (segmentState three) (segmentState four)) ->
  (0 tailLink : segmentRight three = MoreTransitions edge (segmentRight four)) ->
  appendTransitions (retirePairPrefix actual three) (MoreTransitions edge NoTransitions) = removePairPrefix actual four
retireWholePrefixLink {actual} three four edge tailLink =
  trans (appendTransitionsAssociative (passagePrefix (reachedPassage actual)) (segmentLeft three) (MoreTransitions edge NoTransitions))
    (cong (appendTransitions (passagePrefix (reachedPassage actual))) (retirePrefixLink three four edge tailLink))
