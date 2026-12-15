module DGamma.L2R81QuietExtensionAtMixedCut

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R26WordBirth
import DGamma.L2R32PhysicalCuts
import DGamma.L2R72RestoredPassage
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R74QuietExtension
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R77MixedRootEdge
import DGamma.L2R81AppendReleaseQuiet
import DGamma.L2R81MixedRetainedPrefixQuiet

%default total
%unbound_implicits off

||| Factor the exact known prefix and the real Root from any reached mixed
||| tape. The caller must still prove the replayed residual and suffix
||| quiet from their own physical sources, in particular the Remove.
export
0 quietExtensionAtMixedCut :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} -> (middle : MixedPacketRead actual slot) ->
  (0 replayQuiet : (past : Transitions first (mixedInserted middle)) -> (seed : Component Bool (\_ => Unit) Unit String) ->
    ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past
      (appendTransitions (replayedTape (mixedCoreRest middle)) (replayedTape (mixedSuffix middle)))) ->
  QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix (reachedPassage actual)) (mixedPacketTape middle)
quietExtensionAtMixedCut {actual} middle replayQuiet = MkQuietExtension
  (appendTransitions (segmentLeft (mixedCut middle)) following)
  (nativeTrailOfChain (appendTransitions (segmentLeft (mixedCut middle)) following))
  (sym (appendTransitionsAssociative (passagePrefix (reachedPassage actual)) (segmentLeft (mixedCut middle)) following))
  (\seed => appendReleaseQuiet (passagePrefix (reachedPassage actual)) (segmentLeft (mixedCut middle))
    (mixedRetainedPrefixQuiet actual (mixedCut middle) seed)
    (NativeCutStep Refl (replayQuiet (appendTransitions
      (appendTransitions (passagePrefix (reachedPassage actual)) (segmentLeft (mixedCut middle)))
      (MoreTransitions (mixedRootEdge middle) NoTransitions)) seed)))
  where
    0 following : Transitions (segmentState (mixedCut middle)) (replayedEnd (mixedSuffix middle))
    following = MoreTransitions (mixedRootEdge middle) (appendTransitions (replayedTape (mixedCoreRest middle)) (replayedTape (mixedSuffix middle)))
