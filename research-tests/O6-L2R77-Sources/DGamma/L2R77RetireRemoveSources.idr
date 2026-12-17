module DGamma.L2R77RetireRemoveSources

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

%default total
%unbound_implicits off

||| The paired continuation heads both see the retired ChildOf 2 at
||| their actual Remove sources. The right lookup follows from the actual
||| post-pair ordered snapshot, not from either Remove's label.
export
0 retireRemoveSources : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {four : MixedPacketRead actual (FS (FS (FS FZ)))} -> {three : MixedPacketRead actual (FS (FS FZ))} ->
  (neighbors : RetireNeighbors four three) ->
  (lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{fst fixtureDictionaries} 5 (registry (mixedInserted four)) = Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2))),
   lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{fst fixtureDictionaries} 5 (registry (reachedRetired neighbors)) = Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2))))
retireRemoveSources {four} neighbors =
  (mixedRetiredChild four,
   trans (sym (extensionalLookup (snapshotIntoExtensional (fst fixtureDictionaries) (mixedInserted four)
     (reachedRetired neighbors) (retireLocalSquare neighbors)) 5)) (mixedRetiredChild four))
