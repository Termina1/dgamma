module DGamma.L2R77MixedSuffixGrammar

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

import Data.List.Quantifiers
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R76FrameSuffixGrammar
import DGamma.L2R76SnapshotSuffixAction
import DGamma.L2R76SuffixFrameRequests

%default total
%unbound_implicits off

||| Only the post-core suffix has the R72 Root/Retire grammar. Carry
||| that grammar along the witnessed request equation to this replay.
export
0 mixedSuffixGrammar : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} -> (middle : MixedPacketRead actual slot) ->
  All (\sig => SnapshotSuffixAction (fst sig)) (nativeRequests (replayedTape (mixedSuffix middle)))
mixedSuffixGrammar {actual} middle =
  replace {p = All (\sig => SnapshotSuffixAction (fst sig))}
    (trans (suffixFrameRequests (suffixNativeFrames (restoredSquare actual))) (sym (replayedRequests (mixedSuffix middle))))
    (frameSuffixGrammar (suffixNativeFrames (restoredSquare actual)))
