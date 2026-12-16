module DGamma.L2R77RetireNeighbors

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

%default total
%unbound_implicits off

||| Native adjacent pair at the same retained count-three prefix. The
||| two actual post-pair Remove heads are retained for the next proof.
public export
record RetireNeighbors
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String}
  {run : Transitions first oldEnd} {root : Nat} {comp : Component Bool (\_ => Unit) Unit String}
  {actual : RestoredPassage run root comp newEnd}
  (four : MixedPacketRead actual (FS (FS (FS FZ)))) (three : MixedPacketRead actual (FS (FS FZ))) where
  constructor MkRetireNeighbors
  0 reachedRetired : SystemState Nat Bool (\_ => Unit) Unit String
  0 oldRetire : Transition (segmentState (mixedCut three)) (segmentState (mixedCut four))
  0 newRetire : Transition (mixedInserted three) reachedRetired
  0 oldDrop : Transition (mixedInserted four) (replayedEnd (mixedCoreRest four))
  0 newDrop : Transition reachedRetired (replayedEnd (mixedCoreRest three))
  0 oldRetireAction : transitionAction oldRetire = ORetire 5
  0 newRetireAction : transitionAction newRetire = ORetire 5
  0 oldDropAction : transitionAction oldDrop = ORemove 5
  0 newDropAction : transitionAction newDrop = ORemove 5
  0 oldRetireTag : transitionTag oldRetire = ORetireTag
  0 newRetireTag : transitionTag newRetire = ORetireTag
  0 oldDropTag : transitionTag oldDrop = ORemoveTag
  0 newDropTag : transitionTag newDrop = ORemoveTag
  0 oldNeighborSplit : appendTransitions (retirePairPrefix actual (mixedCut three))
    (MoreTransitions oldRetire (MoreTransitions (mixedRootEdge four) (MoreTransitions oldDrop (replayedTape (mixedSuffix four))))) = mixedPacketTape four
  0 newNeighborSplit : appendTransitions (retirePairPrefix actual (mixedCut three))
    (MoreTransitions (mixedRootEdge three) (MoreTransitions newRetire (MoreTransitions newDrop (replayedTape (mixedSuffix three))))) = mixedPacketTape three
