module DGamma.L2R78FinishNewSplit

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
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
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R77MixedRootEdge
import DGamma.L2R78FinishPairPrefix

import DGamma.L2R75NativeRequests

%default total
%unbound_implicits off

||| The exact k=2 tape has Root then Finish then its actual Retire/Remove.
export
0 finishNewSplit :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (two : MixedPacketRead actual (FS FZ)) ->
  {finished, retired : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (finish : Transition (mixedInserted two) finished) -> (retire : Transition finished retired) ->
  (drop : Transition retired (replayedEnd (mixedCoreRest two))) ->
  (0 coreExact : replayedTape (mixedCoreRest two) = MoreTransitions finish (MoreTransitions retire (MoreTransitions drop NoTransitions))) ->
  appendTransitions (finishPairPrefix actual (mixedCut two))
    (MoreTransitions (mixedRootEdge two) (MoreTransitions finish (MoreTransitions retire
      (MoreTransitions drop (replayedTape (mixedSuffix two)))))) = mixedPacketTape two
finishNewSplit {actual} two finish retire drop coreExact =
  cong (\core => appendTransitions (finishPairPrefix actual (mixedCut two))
    (MoreTransitions (mixedRootEdge two) (appendTransitions core (replayedTape (mixedSuffix two))))) (sym coreExact)
