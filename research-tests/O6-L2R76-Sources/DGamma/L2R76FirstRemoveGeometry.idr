module DGamma.L2R76FirstRemoveGeometry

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
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75CheckedReplay
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R76RemovePairPrefix
import DGamma.L2R76MixedRemovePairSplit
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R18NativePassage
import DGamma.L2R18ReleaseInterval
import DGamma.L2R76FourCutRemoveStep
import DGamma.L2R76MixedRemoveRead
import DGamma.L2R76NativeWordFromRequests
import DGamma.L2R76OldRemovePairSplit
import DGamma.L2R76RemoveLateRoot
import DGamma.L2R76SuffixFrameRequests

%default total
%unbound_implicits off

||| This is the actual R18 geometry for the first adjacent crossing, with
||| one shared prefix, the two real orders and the same requested payload.
||| No endpoint equivalence, order relation or lex descent is assumed here.
export
0 firstRemoveGeometry : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  (geometry : NativeRootPassage Nat Bool Unit String (\_ => Unit) run (mixedPacketTape middle) **
    (passageRoot geometry = root, passageComponent geometry = comp, passageCrossed geometry = ORemove 5,
      transitionCount (passagePrefix geometry) = transitionCount (passagePrefix (reachedPassage actual)) + 4))
firstRemoveGeometry {actual} middle = case mixedRemoveRead middle of
  (edge ** (exact, label, _)) =>
    (MkNativeRootPassage (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) (ORemove 5)
      (segmentState (mixedCut middle)) (oldFamily actual 5) (lateRootState (restoredSquare actual))
      (mixedInserted middle) (replayedEnd (mixedCoreRest middle))
      (removePairPrefix actual (mixedCut middle))
      (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) ORemoveTag (fourCutRemoveStep actual (mixedCut middle)))
      (removeLateRoot actual)
      (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
        (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) OInsertTag (mixedRootCheck middle))
      edge (oldRemainder (restoredSquare actual)) (replayedTape (mixedSuffix middle))
      (oldRemainderTrail (restoredSquare actual)) (replayedTrail (mixedSuffix middle))
      Refl label Refl Refl (oldRemovePairSplit actual (mixedCut middle)) (mixedRemovePairSplit middle edge exact) suffixWords **
      (movedRootExact actual, movedComponentExact actual, Refl,
       trans (releaseAppendCount (passagePrefix (reachedPassage actual)) (segmentLeft (mixedCut middle)))
        (cong (transitionCount (passagePrefix (reachedPassage actual)) +) (segmentOffset (mixedCut middle)))))
  where
    0 suffixWords : nativeActionWord (oldRemainderTrail (restoredSquare actual)) =
      nativeActionWord (replayedTrail (mixedSuffix middle))
    suffixWords = trans (nativeWordFromRequests (oldRemainderTrail (restoredSquare actual)))
      (trans (cong (map fst) (trans (suffixFrameRequests (suffixNativeFrames (restoredSquare actual)))
        (sym (replayedRequests (mixedSuffix middle))))) (sym (nativeWordFromRequests (replayedTrail (mixedSuffix middle)))))
