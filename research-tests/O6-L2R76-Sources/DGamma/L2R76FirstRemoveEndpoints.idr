module DGamma.L2R76FirstRemoveEndpoints

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75CheckedReplay
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R76RemovePairPrefix
import Data.List.Quantifiers
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R5Extensional
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R2SmallStates
import DGamma.L2R76Child5RemoveInternal
import DGamma.L2R76FourCutRetired
import DGamma.L2R76FourCutRemoveStep
import DGamma.L2R76FrameSuffixGrammar
import DGamma.L2R76MixedRemovePairSplit
import DGamma.L2R76MixedRemoveRead
import DGamma.L2R76MixedRetiredChild
import DGamma.L2R76OldRemovePairSplit
import DGamma.L2R76RemoveLateRoot
import DGamma.L2R76RemoveLocalSquare
import DGamma.L2R76SnapshotSuffixAction
import DGamma.L2R76SuffixFrameRequests
import DGamma.L2R76SyncActualSuffixes

%default total
%unbound_implicits off

||| The snapshot square at the end of the adjacent pair propagates along
||| the exact old and mixed suffixes; no whole-endpoint premise is supplied.
export
0 firstRemoveEndpoints : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  (RegistryExtensional Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) oldEnd (replayedEnd (mixedSuffix middle)),
   SameExternalOrchestration (fst fixtureDictionaries) (oldRemainder (restoredSquare actual)) (replayedTape (mixedSuffix middle)))
firstRemoveEndpoints {oldEnd} {actual} middle = case mixedRemoveRead middle of
  (edge ** (_, label, _)) => case syncActualSuffixes (fst fixtureDictionaries) (oldRemainder (restoredSquare actual))
    (replayedTape (mixedSuffix middle)) (frameSuffixGrammar (suffixNativeFrames (restoredSquare actual)))
    (trans (suffixFrameRequests (suffixNativeFrames (restoredSquare actual))) (sym (replayedRequests (mixedSuffix middle))))
    (removeLocalSquare middle edge label) of
      (endpoint, external) => (snapshotIntoExtensional (fst fixtureDictionaries) oldEnd (replayedEnd (mixedSuffix middle)) endpoint, external)
