module DGamma.L2R87RemovePassageAt

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R18NativePassage
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75CheckedReplay
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R76FourCutRemoveStep
import DGamma.L2R76MixedRemovePairSplit
import DGamma.L2R76NativeWordFromRequests
import DGamma.L2R76OldRemovePairSplit
import DGamma.L2R76RemoveLateRoot
import DGamma.L2R76RemovePairPrefix
import DGamma.L2R76SuffixFrameRequests

%default total
%unbound_implicits off

||| Expose the R76 Remove geometry at its literal mixed edge. The
||| transparent constructor retains the typed source and four-edge prefix
||| instead of projecting just a transition count from the existential.
public export
0 removePassageAt :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  (edge : Transition (mixedInserted middle) (replayedEnd (mixedCoreRest middle))) ->
  (0 exact : replayedTape (mixedCoreRest middle) = MoreTransitions edge NoTransitions) ->
  (0 label : transitionAction edge = ORemove 5) ->
  NativeRootPassage Nat Bool Unit String (\_ => Unit) run (mixedPacketTape middle)
removePassageAt {actual} middle edge exact label =
  MkNativeRootPassage (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) (ORemove 5)
    (segmentState (mixedCut middle)) (oldFamily actual 5) (lateRootState (restoredSquare actual))
    (mixedInserted middle) (replayedEnd (mixedCoreRest middle))
    (removePairPrefix actual (mixedCut middle))
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) ORemoveTag (fourCutRemoveStep actual (mixedCut middle)))
    (removeLateRoot actual)
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) OInsertTag (mixedRootCheck middle))
    edge (oldRemainder (restoredSquare actual)) (replayedTape (mixedSuffix middle))
    (oldRemainderTrail (restoredSquare actual)) (replayedTrail (mixedSuffix middle))
    Refl label Refl Refl (oldRemovePairSplit actual (mixedCut middle)) (mixedRemovePairSplit middle edge exact) suffixWords
  where
    0 suffixWords : nativeActionWord (oldRemainderTrail (restoredSquare actual)) =
      nativeActionWord (replayedTrail (mixedSuffix middle))
    suffixWords = trans (nativeWordFromRequests (oldRemainderTrail (restoredSquare actual)))
      (trans (cong (map fst) (trans (suffixFrameRequests (suffixNativeFrames (restoredSquare actual)))
        (sym (replayedRequests (mixedSuffix middle))))) (sym (nativeWordFromRequests (replayedTrail (mixedSuffix middle)))))
