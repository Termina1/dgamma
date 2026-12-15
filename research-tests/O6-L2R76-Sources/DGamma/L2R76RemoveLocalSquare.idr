module DGamma.L2R76RemoveLocalSquare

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

%default total
%unbound_implicits off

||| Four actual checked edges form the distinct-name inactive-Root /
||| retired-Child5 local square on ordered native snapshots. No new edge
||| is fired here and no continuation equality is assumed.
export
0 removeLocalSquare : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  (edge : Transition (mixedInserted middle) (replayedEnd (mixedCoreRest middle))) ->
  (0 label : transitionAction edge = ORemove 5) ->
  runtimeSnapshot (lateRootState (restoredSquare actual)) = runtimeSnapshot (replayedEnd (mixedCoreRest middle))
removeLocalSquare {actual} middle edge label = trans late (trans (cong add oldRemove) (sym (trans mixedRemove (trans (cong erase early) commute))))
  where
    0 add : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    add (MkRuntimeSnapshot world rows) = MkRuntimeSnapshot world
      (Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) :: rows)

    0 erase : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    erase (MkRuntimeSnapshot world rows) = MkRuntimeSnapshot world (deleteEntries @{fst fixtureDictionaries} 5 rows)

    0 late : runtimeSnapshot (lateRootState (restoredSquare actual)) = add (runtimeSnapshot (oldFamily actual 5))
    late = rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) (passageRoot (reachedPassage actual))
      (passageComponent (reachedPassage actual)) (oldFamily actual 5) (lateRootState (restoredSquare actual)) OInsertTag
      (nativeLateRoot (restoredSquare actual))

    0 early : runtimeSnapshot (mixedInserted middle) = add (runtimeSnapshot (segmentState (mixedCut middle)))
    early = rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) (passageRoot (reachedPassage actual))
      (passageComponent (reachedPassage actual)) (segmentState (mixedCut middle)) (mixedInserted middle) OInsertTag (mixedRootCheck middle)

    0 oldRemove : runtimeSnapshot (oldFamily actual 5) = erase (runtimeSnapshot (segmentState (mixedCut middle)))
    oldRemove = nativeChildRemoveSnapshot (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) ORemoveTag
      (fourCutRemoveStep actual (mixedCut middle))) Refl

    0 mixedRemove : runtimeSnapshot (replayedEnd (mixedCoreRest middle)) = erase (runtimeSnapshot (mixedInserted middle))
    mixedRemove = nativeChildRemoveSnapshot edge label

    0 commute : erase (add (runtimeSnapshot (segmentState (mixedCut middle)))) = add (erase (runtimeSnapshot (segmentState (mixedCut middle))))
    commute = cong (MkRuntimeSnapshot (worldState (segmentState (mixedCut middle))))
      (localDeleteFreshHead (fst fixtureDictionaries) 5 (passageRoot (reachedPassage actual))
        (freshFiber (passageComponent (reachedPassage actual)) Root) (bindings (registry (segmentState (mixedCut middle))))
        (removeDistinct middle) (decEq @{fst fixtureDictionaries} 5 (passageRoot (reachedPassage actual))) Refl)
