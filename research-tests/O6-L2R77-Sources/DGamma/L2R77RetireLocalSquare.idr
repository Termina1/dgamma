module DGamma.L2R77RetireLocalSquare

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

%default total
%unbound_implicits off

||| Use all four checked edges. Replacing the actual fresh Child5 with
||| its retired value commutes with the different, inactive Root head.
export
0 retireLocalSquare : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {four : MixedPacketRead actual (FS (FS (FS FZ)))} -> {three : MixedPacketRead actual (FS (FS FZ))} ->
  (neighbors : RetireNeighbors four three) ->
  runtimeSnapshot (mixedInserted four) = runtimeSnapshot (reachedRetired neighbors)
retireLocalSquare {actual} {four} {three} neighbors =
  trans late (trans (cong add old) (sym (trans new (trans (cong retire early) commute))))
  where
    0 add : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    add (MkRuntimeSnapshot world rows) = MkRuntimeSnapshot world
      (Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) :: rows)

    0 retire : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    retire (MkRuntimeSnapshot world rows) = MkRuntimeSnapshot world
      (replaceEntries @{fst fixtureDictionaries} 5 (retireFiber (freshFiber (smallComponent False) (ChildOf 2))) rows)

    0 late : runtimeSnapshot (mixedInserted four) = add (runtimeSnapshot (segmentState (mixedCut four)))
    late = rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) (passageRoot (reachedPassage actual))
      (passageComponent (reachedPassage actual)) (segmentState (mixedCut four)) (mixedInserted four) OInsertTag (mixedRootCheck four)

    0 early : runtimeSnapshot (mixedInserted three) = add (runtimeSnapshot (segmentState (mixedCut three)))
    early = rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) (passageRoot (reachedPassage actual))
      (passageComponent (reachedPassage actual)) (segmentState (mixedCut three)) (mixedInserted three) OInsertTag (mixedRootCheck three)

    0 old : runtimeSnapshot (segmentState (mixedCut four)) = retire (runtimeSnapshot (segmentState (mixedCut three)))
    old = nativeChildRetireSnapshot (oldRetire neighbors) (oldRetireAction neighbors) (threeCutChildFresh actual (mixedCut three))

    0 new : runtimeSnapshot (reachedRetired neighbors) = retire (runtimeSnapshot (mixedInserted three))
    new = nativeChildRetireSnapshot (newRetire neighbors) (newRetireAction neighbors) (mixedThreeFresh four three)

    0 commute : retire (add (runtimeSnapshot (segmentState (mixedCut three)))) = add (retire (runtimeSnapshot (segmentState (mixedCut three))))
    commute = cong (MkRuntimeSnapshot (worldState (segmentState (mixedCut three))))
      (localReplaceFreshHead (fst fixtureDictionaries) 5 (passageRoot (reachedPassage actual))
        (retireFiber (freshFiber (smallComponent False) (ChildOf 2))) (freshFiber (passageComponent (reachedPassage actual)) Root)
        (bindings (registry (segmentState (mixedCut three)))) (removeDistinct four)
        (decEq @{fst fixtureDictionaries} 5 (passageRoot (reachedPassage actual))) Refl)
