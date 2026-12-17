module DGamma.L2R84RemoveStructuralRank

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R5RootCatalog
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
import DGamma.L2R76FourCutRemoveStep
import DGamma.L2R76MixedRemoveRead
import DGamma.L2R76NativeWordFromRequests
import DGamma.L2R76OldRemovePairSplit
import DGamma.L2R76RemoveLateRoot
import DGamma.L2R76SuffixFrameRequests

import DGamma.L2R74OldQuietExtension
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R77RankedNativeLex
import DGamma.L2R77RemovePrefixTrail
import DGamma.L2R77RemovePrefixCount
import DGamma.L2R81MixedFourQuietExtension
import DGamma.L2R84RankAtMixedEarlyBirth

%default total
%unbound_implicits off

||| Descend at the physical Remove crossing, using quietness of the
||| *literal original* k=5 tape. Keep the dependent shared prefix visible
||| when assembling R76's geometry from the very same checked edges and
||| splits: the older existential interface exposes its count, not its trace.
export
0 removeStructuralRank :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) (mixedPacketTrail middle) root
    (length (scanRootCatalog 0 (removePrefixTrail actual (mixedCut middle))))
removeStructuralRank {actual} admitted middle = case mixedRemoveRead middle of
  (edge ** (exact, label, _)) => replace {p = ranking} (movedRootExact actual)
    (rankAtMixedEarlyBirth admitted middle (geometry edge exact label)
      (segmentLeft (mixedCut middle)) Refl (removePrefixCount actual (mixedCut middle))
      (oldQuietExtension actual) (mixedFourQuietExtension middle)
      (removePrefixTrail actual (mixedCut middle)) (originalMacroTrail actual) nonBirth)
  where
    0 ranking : Nat -> Type
    ranking selected = RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries)
      (originalMacroTrail actual) (mixedPacketTrail middle) selected
      (length (scanRootCatalog 0 (removePrefixTrail actual (mixedCut middle))))

    0 nonBirth : (actor : Nat) -> (component : Component Bool (\_ => Unit) Unit String) ->
      Not (ORemove 5 = OInsert actor Root component)
    nonBirth _ _ Refl impossible

    0 suffixWords : nativeActionWord (oldRemainderTrail (restoredSquare actual)) =
      nativeActionWord (replayedTrail (mixedSuffix middle))
    suffixWords = trans (nativeWordFromRequests (oldRemainderTrail (restoredSquare actual)))
      (trans (cong (map fst) (trans (suffixFrameRequests (suffixNativeFrames (restoredSquare actual)))
        (sym (replayedRequests (mixedSuffix middle))))) (sym (nativeWordFromRequests (replayedTrail (mixedSuffix middle)))))

    0 geometry : (edge : Transition (mixedInserted middle) (replayedEnd (mixedCoreRest middle))) ->
      (0 exact : replayedTape (mixedCoreRest middle) = MoreTransitions edge NoTransitions) ->
      (0 label : transitionAction edge = ORemove 5) ->
      NativeRootPassage Nat Bool Unit String (\_ => Unit) run (mixedPacketTape middle)
    geometry edge exact label =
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
