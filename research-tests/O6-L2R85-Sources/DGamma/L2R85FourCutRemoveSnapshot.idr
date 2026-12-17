module DGamma.L2R85FourCutRemoveSnapshot

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R14LocalOperations
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R76FourCutRemoveStep
import DGamma.L2R76NativeChildRemoveSnapshot
import DGamma.L2R76RootInsertSnapshot
import DGamma.L2R85RootDiffersFromChild

%default total
%unbound_implicits off

||| The suffix entrance agrees with the authentic original late Root in
||| *ordered* bindings and world. This is the addition/deletion square of
||| these two checked edges, not an upgrade of registry extensionality.
export
0 fourCutRemoveSnapshot :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (cut : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  (inserted, removed : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 rootCheck : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
      (segmentState cut) = Just (OInsertTag, inserted)) ->
  (edge : Transition inserted removed) -> (0 label : transitionAction edge = ORemove 5) ->
  runtimeSnapshot (lateRootState (restoredSquare actual)) = runtimeSnapshot removed
fourCutRemoveSnapshot actual cut inserted removed rootCheck edge label =
  trans late (trans (cong add oldRemove) (sym (trans mixedRemove (trans (cong erase early) commute))))
  where
    add : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    add (MkRuntimeSnapshot ambient rows) = MkRuntimeSnapshot ambient
      (Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) :: rows)

    erase : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    erase (MkRuntimeSnapshot ambient rows) = MkRuntimeSnapshot ambient (deleteEntries @{fst fixtureDictionaries} 5 rows)

    0 late : runtimeSnapshot (lateRootState (restoredSquare actual)) = add (runtimeSnapshot (oldFamily actual 5))
    late = rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) (passageRoot (reachedPassage actual))
      (passageComponent (reachedPassage actual)) (oldFamily actual 5) (lateRootState (restoredSquare actual)) OInsertTag
      (nativeLateRoot (restoredSquare actual))

    0 early : runtimeSnapshot inserted = add (runtimeSnapshot (segmentState cut))
    early = rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) (passageRoot (reachedPassage actual))
      (passageComponent (reachedPassage actual)) (segmentState cut) inserted OInsertTag rootCheck

    0 oldRemove : runtimeSnapshot (oldFamily actual 5) = erase (runtimeSnapshot (segmentState cut))
    oldRemove = nativeChildRemoveSnapshot (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) ORemoveTag
      (fourCutRemoveStep actual cut)) Refl

    0 mixedRemove : runtimeSnapshot removed = erase (runtimeSnapshot inserted)
    mixedRemove = nativeChildRemoveSnapshot edge label

    0 commute : erase (add (runtimeSnapshot (segmentState cut))) = add (erase (runtimeSnapshot (segmentState cut)))
    commute = cong (MkRuntimeSnapshot (worldState (segmentState cut)))
      (localDeleteFreshHead (fst fixtureDictionaries) 5 (passageRoot (reachedPassage actual))
        (freshFiber (passageComponent (reachedPassage actual)) Root) (bindings (registry (segmentState cut)))
        (\same => rootDiffersFromChild (oldFamily actual) (newFamily actual) (reachedPassage actual) (sym same))
        (decEq @{fst fixtureDictionaries} 5 (passageRoot (reachedPassage actual))) Refl)
