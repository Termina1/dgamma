module DGamma.L2R77ReadRetireNeighbors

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

import DGamma.L2R76MixedRemoveRead
import DGamma.L2R77MixedThreeRead
import DGamma.L2R77OldRetireRead
import DGamma.L2R77RetireOldSplit
import DGamma.L2R77RetireNewSplit
import DGamma.L2R77RetireNeighbors

%default total
%unbound_implicits off

||| Produce both actual neighboring geometries from the two successful
||| readbacks of the same original, without another application trial.
export
0 readRetireNeighbors : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (four : MixedPacketRead actual (FS (FS (FS FZ)))) -> (three : MixedPacketRead actual (FS (FS FZ))) ->
  RetireNeighbors four three
readRetireNeighbors {actual} four three =
  case oldRetireRead actual (mixedCut three) (mixedCut four) of
    (old ** (oldExact, oldAction, oldTag)) => case mixedRemoveRead four of
      (leftDrop ** (leftExact, leftAction, leftTag)) => case mixedThreeRead three of
        (retired ** (new ** (rightDrop ** (rightExact, newAction, newTag, rightAction, rightTag)))) =>
          MkRetireNeighbors retired old new leftDrop rightDrop oldAction newAction leftAction rightAction
            oldTag newTag leftTag rightTag (retireOldSplit (mixedCut three) four old leftDrop oldExact leftExact)
            (retireNewSplit three new rightDrop rightExact)
