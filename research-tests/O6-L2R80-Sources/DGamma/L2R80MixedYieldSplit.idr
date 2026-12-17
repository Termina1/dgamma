module DGamma.L2R80MixedYieldSplit

import Data.DPair
import Data.Fin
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
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R77MixedRootEdge

%default total
%unbound_implicits off

||| Regroup the literal k=1 tape at the common prefix, using the singleton
||| cut and edge recovered by oneCutChildInsert. No replacement replay.
export
0 mixedYieldSplit :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (child : Transition (oldFamily actual 0) (segmentState (mixedCut one))) ->
  (0 exact : segmentLeft (mixedCut one) = MoreTransitions child NoTransitions) ->
  appendTransitions (passagePrefix (reachedPassage actual))
    (MoreTransitions child (MoreTransitions (mixedRootEdge one)
      (appendTransitions (replayedTape (mixedCoreRest one)) (replayedTape (mixedSuffix one))))) = mixedPacketTape one
mixedYieldSplit {actual} one child exact = trans
  (sym (appendTransitionsAssociative (passagePrefix (reachedPassage actual)) (MoreTransitions child NoTransitions)
    (MoreTransitions (mixedRootEdge one) (appendTransitions (replayedTape (mixedCoreRest one)) (replayedTape (mixedSuffix one))))))
  (cong (\segment => appendTransitions (appendTransitions (passagePrefix (reachedPassage actual)) segment)
    (MoreTransitions (mixedRootEdge one) (appendTransitions (replayedTape (mixedCoreRest one)) (replayedTape (mixedSuffix one)))))
    (sym exact))
