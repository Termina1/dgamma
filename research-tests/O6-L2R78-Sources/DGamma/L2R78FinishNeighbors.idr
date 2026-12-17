module DGamma.L2R78FinishNeighbors

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.L2R2SmallStates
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

||| Literal adjacent Finish/Root and Root/Finish cuts, with both actual
||| post-pair Retire/Remove continuations.
public export
record FinishNeighbors
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String}
  {run : Transitions first oldEnd} {root : Nat} {comp : Component Bool (\_ => Unit) Unit String}
  {actual : RestoredPassage run root comp newEnd}
  (three : MixedPacketRead actual (FS (FS FZ))) (two : MixedPacketRead actual (FS FZ)) where
  constructor MkFinishNeighbors
  0 rightFinished : SystemState Nat Bool (\_ => Unit) Unit String
  0 leftRetired : SystemState Nat Bool (\_ => Unit) Unit String
  0 rightRetired : SystemState Nat Bool (\_ => Unit) Unit String
  0 finishLeft : Transition (segmentState (mixedCut two)) (segmentState (mixedCut three))
  0 finishRight : Transition (mixedInserted two) rightFinished
  0 retireLeft : Transition (mixedInserted three) leftRetired
  0 retireRight : Transition rightFinished rightRetired
  0 removeLeft : Transition leftRetired (replayedEnd (mixedCoreRest three))
  0 removeRight : Transition rightRetired (replayedEnd (mixedCoreRest two))
  0 leftFinishLabel : transitionAction finishLeft = LAdvance 2
  0 rightFinishLabel : transitionAction finishRight = LAdvance 2
  0 leftRetireLabel : transitionAction retireLeft = ORetire 5
  0 rightRetireLabel : transitionAction retireRight = ORetire 5
  0 leftRemoveLabel : transitionAction removeLeft = ORemove 5
  0 rightRemoveLabel : transitionAction removeRight = ORemove 5
  0 leftFinishTag : transitionTag finishLeft = LFinishTag
  0 rightFinishTag : transitionTag finishRight = LFinishTag
  0 leftRetireTag : transitionTag retireLeft = ORetireTag
  0 rightRetireTag : transitionTag retireRight = ORetireTag
  0 leftRemoveTag : transitionTag removeLeft = ORemoveTag
  0 rightRemoveTag : transitionTag removeRight = ORemoveTag
  0 leftFinishSplit : appendTransitions (finishPairPrefix actual (mixedCut two))
    (MoreTransitions finishLeft (MoreTransitions (mixedRootEdge three) (MoreTransitions retireLeft
      (MoreTransitions removeLeft (replayedTape (mixedSuffix three)))))) = mixedPacketTape three
  0 rightFinishSplit : appendTransitions (finishPairPrefix actual (mixedCut two))
    (MoreTransitions (mixedRootEdge two) (MoreTransitions finishRight (MoreTransitions retireRight
      (MoreTransitions removeRight (replayedTape (mixedSuffix two)))))) = mixedPacketTape two
  0 rightNativeCore : replayedTape (mixedCoreRest two) =
    MoreTransitions finishRight (MoreTransitions retireRight (MoreTransitions removeRight NoTransitions))
