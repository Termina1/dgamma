module DGamma.L2R76FirstRemoveExternal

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
import DGamma.L2R76FirstRemoveEndpoints
import DGamma.L2R76PrefixAdjacentOrder

%default total
%unbound_implicits off

||| Compare the actual full original and mixed tapes, using the two
||| authenticated local decompositions and the reached suffix comparison.
export
0 firstRemoveExternal : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  SameExternalOrchestration (fst fixtureDictionaries) run (mixedPacketTape middle)
firstRemoveExternal {run} {actual} middle = case mixedRemoveRead middle of
  (edge ** (exact, label, _)) => transportBoth
    (oldRemovePairSplit actual (mixedCut middle)) (mixedRemovePairSplit {actual} middle edge exact)
    (prefixAdjacentOrder (fst fixtureDictionaries) (removePairPrefix actual (mixedCut middle))
      oldRemove (removeLateRoot actual) (oldRemainder (restoredSquare actual)) early edge (replayedTape (mixedSuffix middle))
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
      Refl Refl (RootInsertStep Refl) (RootInsertStep Refl)
      (child5RemoveInternal oldRemove Refl (fourCutRetired actual (mixedCut middle)))
      (child5RemoveInternal edge label (mixedRetiredChild middle)) (snd (firstRemoveEndpoints middle)))
  where
    0 transportBoth : {left : Transitions first oldEnd} -> {right : Transitions first (replayedEnd (mixedSuffix middle))} ->
      (0 eqLeft : left = run) -> (0 eqRight : right = mixedPacketTape middle) ->
      SameExternalOrchestration (fst fixtureDictionaries) left right ->
      SameExternalOrchestration (fst fixtureDictionaries) run (mixedPacketTape middle)
    transportBoth {right} eqLeft eqRight same = replace {p = SameExternalOrchestration (fst fixtureDictionaries) run} eqRight
      (replace {p = \tape => SameExternalOrchestration (fst fixtureDictionaries) tape right} eqLeft same)

    0 oldRemove : Transition (segmentState (mixedCut middle)) (oldFamily actual 5)
    oldRemove = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) ORemoveTag (fourCutRemoveStep actual (mixedCut middle))

    0 early : Transition (segmentState (mixedCut middle)) (mixedInserted middle)
    early = Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) OInsertTag (mixedRootCheck middle)
