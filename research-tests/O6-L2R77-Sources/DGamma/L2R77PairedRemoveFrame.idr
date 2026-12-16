module DGamma.L2R77PairedRemoveFrame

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
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R14LocalOperations
import DGamma.L2R76FourCutRemoveStep
import DGamma.L2R76RemoveDistinct
import DGamma.L2R76RootInsertSnapshot
import DGamma.L2R76NativeChildRemoveSnapshot

import DGamma.L2R2SmallStates
import DGamma.L2R77NativeChildRetireSnapshot
import DGamma.L2R77MixedThreeFresh
import DGamma.L2R77ThreeCutChildFresh
import DGamma.L2R77RetireNeighbors

import DGamma.L2R5Extensional
import DGamma.L2R76SnapshotSuffixAction
import DGamma.L2R76MixedRetiredChild
import DGamma.L2R77RetireLocalSquare

import DGamma.L2R76Child5RemoveInternal
import DGamma.L2R77RetireRemoveSources

%default total
%unbound_implicits off

||| Explicit child Remove frame before the Root/Retire suffix fold.
||| Both physical heads are observed internal on their own source rows;
||| both deletes act on equal ordered snapshots and retain the world.
export
0 pairedRemoveFrame : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {four : MixedPacketRead actual (FS (FS (FS FZ)))} -> {three : MixedPacketRead actual (FS (FS FZ))} ->
  (neighbors : RetireNeighbors four three) ->
  (runtimeSnapshot (replayedEnd (mixedCoreRest four)) = runtimeSnapshot (replayedEnd (mixedCoreRest three)),
   Not (RootOrchestrationStep (fst fixtureDictionaries) (oldDrop neighbors)),
   Not (RootOrchestrationStep (fst fixtureDictionaries) (newDrop neighbors)))
pairedRemoveFrame neighbors = case retireRemoveSources neighbors of
  (left, right) =>
    (trans (nativeChildRemoveSnapshot (oldDrop neighbors) (oldDropAction neighbors))
      (trans (cong erase (retireLocalSquare neighbors)) (sym (nativeChildRemoveSnapshot (newDrop neighbors) (newDropAction neighbors)))),
     child5RemoveInternal (oldDrop neighbors) (oldDropAction neighbors) left,
     child5RemoveInternal (newDrop neighbors) (newDropAction neighbors) right)
  where
    0 erase : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    erase (MkRuntimeSnapshot world rows) = MkRuntimeSnapshot world (deleteEntries @{fst fixtureDictionaries} 5 rows)
