module DGamma.L2R78FinishPairedRemove

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R72RestoredPassage
import DGamma.L2R78FinishNeighbors
import DGamma.L2R78RetainedFinish
import DGamma.L2R76Child5RemoveInternal
import DGamma.L2R76NativeChildRemoveSnapshot
import DGamma.L2R78FinishPairedRetire
import DGamma.L2R78FinishRemoveSources

%default total
%unbound_implicits off

||| Use the already-compared native Retire results to compare both real
||| deletion snapshots. Each Remove is internal on its own retired child.
export
0 finishPairedRemove :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {three : MixedPacketRead actual (FS (FS FZ))} -> {two : MixedPacketRead actual (FS FZ)} ->
  (neighbors : FinishNeighbors three two) -> RetainedFinish (mixedCoreRest two) ->
  (runtimeSnapshot (replayedEnd (mixedCoreRest three)) = runtimeSnapshot (replayedEnd (mixedCoreRest two)),
   Not (RootOrchestrationStep (fst fixtureDictionaries) (removeLeft neighbors)),
   Not (RootOrchestrationStep (fst fixtureDictionaries) (removeRight neighbors)))
finishPairedRemove neighbors retained = case finishRemoveSources neighbors retained of
  (left, right) =>
    (trans (nativeChildRemoveSnapshot (removeLeft neighbors) (leftRemoveLabel neighbors))
      (trans (cong erase (fst (finishPairedRetire neighbors retained)))
        (sym (nativeChildRemoveSnapshot (removeRight neighbors) (rightRemoveLabel neighbors)))),
     child5RemoveInternal (removeLeft neighbors) (leftRemoveLabel neighbors) left,
     child5RemoveInternal (removeRight neighbors) (rightRemoveLabel neighbors) right)
  where
    0 erase : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    erase (MkRuntimeSnapshot ambient entries) = MkRuntimeSnapshot ambient (deleteEntries @{fst fixtureDictionaries} 5 entries)
