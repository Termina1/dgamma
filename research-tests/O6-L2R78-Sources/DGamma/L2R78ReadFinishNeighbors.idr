module DGamma.L2R78ReadFinishNeighbors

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

import DGamma.L2R77MixedThreeRead
import DGamma.L2R78OldFinishRead
import DGamma.L2R78MixedTwoRead
import DGamma.L2R78FinishOldSplit
import DGamma.L2R78FinishNewSplit
import DGamma.L2R78FinishNeighbors

%default total
%unbound_implicits off

||| Build both native splits from the original bridge and width-first
||| reads of the two supplied tapes; no replay is started here.
export
0 readFinishNeighbors :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (three : MixedPacketRead actual (FS (FS FZ))) -> (two : MixedPacketRead actual (FS FZ)) -> FinishNeighbors three two
readFinishNeighbors {actual} three two = case oldFinishRead actual (mixedCut two) (mixedCut three) of
  (finishOld ** (tailLink, oldLabel, oldTag)) => case mixedThreeRead three of
    (one ** (retireOld ** (removeOld ** (leftCore, oldRetire, oldRetireTag, oldRemove, oldRemoveTag)))) =>
      case mixedTwoRead two of
        (finishEnd ** (twoEnd ** (finishNew ** (retireNew ** (removeNew **
          (rightCore, newLabel, newTag, newRetire, newRetireTag, newRemove, newRemoveTag)))))) =>
          MkFinishNeighbors finishEnd one twoEnd finishOld finishNew retireOld retireNew removeOld removeNew
            oldLabel newLabel oldRetire newRetire oldRemove newRemove oldTag newTag
            oldRetireTag newRetireTag oldRemoveTag newRemoveTag
            (finishOldSplit (mixedCut two) three finishOld retireOld removeOld tailLink leftCore)
            (finishNewSplit two finishNew retireNew removeNew rightCore) rightCore
